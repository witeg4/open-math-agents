import PathSound

namespace MixedSeedPaths
open Finset TernaryPrimePath

inductive Path (base exponent : ℕ) : ℕ → Prop
  | seed {q} (prime : q.Prime) (large : 5≤q) (hit : q∣base^exponent+1) : Path base exponent q
  | next {p q} (prev : Path base exponent p) (prime : q.Prime) (large : 5≤q)
      (edge : q∣p+1) : Path base exponent q

structure Root (n base exponent : ℕ) : Prop where
  mem : base∈n.primeFactors
  lift : ∃ k,n.factorization base=exponent*(2*k+1)

theorem seed_term {n base e q : ℕ} (r : Root n base e) (hit : q∣base^e+1) : q∣term n base := by
  obtain ⟨k,he⟩ := r.lift
  have odd : Odd (2*k+1) := ⟨k,rfl⟩
  have h : base^e+1∣base^(n.factorization base)+1 := by
    simpa only [he,pow_mul,one_pow] using odd.nat_add_dvd_pow_add_pow (x:=base^e) (y:=1)
  simpa only [term,Nat.add_comm] using hit.trans h

theorem facts {n j b e q : ℕ} (m : Model j n) (r : Root n b e) (path : Path b e q) :
    q∈n.primeFactors ∧ q.Prime ∧ 5≤q := by
  induction path with
  | seed pr large hit =>
    exact ⟨enter m pr large ((seed_term r hit).trans (term_dvd m r.mem)),pr,large⟩
  | next prev pr large edge ih =>
    obtain ⟨pm,pp,pb⟩ := ih
    have d := term_dvd m pm
    rw [term,simple_exp m pp pb pm,pow_one,Nat.add_comm] at d
    exact ⟨enter m pr large (edge.trans d),pr,large⟩

theorem edge_term {n j b e p q : ℕ} (m : Model j n) (root : Root n b e)
    (path : Path b e p) (edge : q∣p+1) : q∣term n p := by
  obtain ⟨pm,pp,pb⟩ := facts m root path
  simpa only [term,simple_exp m pp pb pm,pow_one,Nat.add_comm] using edge

theorem distinct_donors {j n q r s : ℕ} (m : Model j n) (qp : q.Prime) (large : 5≤q)
    (diff : r≠s) (rm : r∈n.primeFactors) (sm : s∈n.primeFactors)
    (rd : q∣term n r) (sd : q∣term n s) : False := by
  have sub : ({r,s}:Finset ℕ)⊆n.primeFactors := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  have ds := Finset.prod_dvd_prod_of_subset _ _ (term n) sub
  simp only [Finset.prod_insert (show r∉({s}:Finset ℕ) by simpa using diff),Finset.prod_singleton] at ds
  rw [show (∏ q∈n.primeFactors,term n q)=2*n from OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul m.unit] at ds
  exact no_square m qp large (by simpa only [pow_two] using (Nat.mul_dvd_mul rd sd).trans ds)

/-- The two seed components cannot reach the same ordinary prime at any depth. -/
theorem disjoint {n j a e q : ℕ} (m : Model j n) (binary : Root n 2 a) (ternary : Root n 3 e)
    (left : Path 2 a q) (right : Path 3 e q) : False := by
  induction left with
  | seed qp low hd =>
    cases right with
    | seed _ _ td =>
      exact distinct_donors m qp low (by decide : 2≠3) binary.mem ternary.mem
        (seed_term binary hd) (seed_term ternary td)
    | next prev _ _ td =>
      obtain ⟨pm,_,big⟩ := facts m ternary prev
      exact distinct_donors m qp low (by omega) binary.mem pm
        (seed_term binary hd) (edge_term m ternary prev td)
  | @next p q prev qp low hd ih =>
    obtain ⟨pm,_,big⟩ := facts m binary prev
    cases right with
    | seed _ _ td =>
      exact distinct_donors m qp low (by omega) pm ternary.mem
        (edge_term m binary prev hd) (seed_term ternary td)
    | @next s _ other _ _ td =>
      by_cases same : p=s
      · subst s
        exact ih other
      · exact distinct_donors m qp low same pm (facts m ternary other).1
          (edge_term m binary prev hd) (edge_term m ternary other td)

#print axioms disjoint
end MixedSeedPaths
