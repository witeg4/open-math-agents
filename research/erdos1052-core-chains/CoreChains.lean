import Mathlib

/-! Fixed-core obstructions from two occurrences of the same external prime.
The squarefree support argument is from aroth01's event notes 77035 and 77475. -/
namespace CoreChains
open Finset

def unitaryFactor (n : ℕ) := ∏ p∈n.primeFactors,(1+p^n.factorization p)

def chainOK (f : ℕ) : List ℕ → Bool
  | [] => true
  | q :: tail =>
    decide (q.Prime ∧ q≠2 ∧ q≠3 ∧ (q∣f ∨ ∃ r∈tail.toFinset,q∣1+r)) && chainOK f tail

def check (b t : ℕ) (path : List ℕ) : Bool :=
  decide (0<b ∧ t.Prime ∧ t≠2 ∧ t≠3 ∧ t^2∣(3^b+1)*∏ q∈path.toFinset,(1+q)) &&
    chainOK (3^b+1) path

private theorem external {p a c : ℕ} (hp : p.Prime) (diff : p≠2) (off : ¬p∣c) :
    Nat.Coprime p (2*(2^a*c)) := by
  apply hp.coprime_iff_not_dvd.mpr
  have n2 : ¬p∣2 := fun d => diff ((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left hp.ne_one)
  exact fun d => (hp.dvd_mul.mp d).elim n2 (fun dv => (hp.dvd_mul.mp dv).elim
    (fun pw => n2 (hp.dvd_of_dvd_pow pw)) off)

private theorem no_square {S : Finset ℕ} (hS : ∀ p∈S,p.Prime) {q : ℕ} (hq : q.Prime) :
    ¬q^2∣∏ p∈S,p := by
  classical
  intro h
  by_cases hqS : q∈S
  · rw [← mul_prod_erase S (fun p => p) hqS] at h
    have h' : q∣∏ p∈S.erase q,p := (Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa [pow_two] using h)
    obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h'
    exact (ne_of_mem_erase hp) ((Nat.prime_dvd_prime_iff_eq hq (hS _ (mem_of_mem_erase hp))).mp dv).symm
  · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp ((dvd_pow_self q two_ne_zero).trans h)
    exact hqS (((Nat.prime_dvd_prime_iff_eq hq (hS _ hp)).mp dv).symm ▸ hp)

theorem seed {a c b k : ℕ} (hc : 0<c) (pos : 0<b) (e : c.factorization 3=b*(2*k+1)) :
    3^b+1∣unitaryFactor (2^a*c) := by
  have off : ¬3∣2^a := fun d => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow d)
  have eq : (2^a*c).factorization 3=c.factorization 3 := by
    rw [Nat.factorization_mul (by positivity) hc.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd off,zero_add]
  have nz : 2^a*c≠0 := by positivity
  have h3 : 3∈(2^a*c).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (by rw [eq,e]; positivity), nz⟩
  have component := dvd_prod_of_mem (fun p : ℕ => 1+p^(2^a*c).factorization p) h3
  rw [eq,e,pow_mul,add_comm 1] at component
  apply dvd_trans _ component
  have odd : Odd (2*k+1) := ⟨k,rfl⟩
  simpa using odd.nat_add_dvd_pow_add_pow (3^b) 1

private theorem force {a c f u : ℕ} {S : Finset ℕ} (hS : ∀ p∈S,p.Prime)
    (E : u*(∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p)) (seedD : f∣u)
    (path : List ℕ) (valid : chainOK f path=true) (off : ∀ p∈path.toFinset,¬p∣c) :
    path.toFinset⊆S := by
  induction path with
  | nil => simp
  | cons q tail ih =>
    obtain ⟨small,rest⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨qp,q2,_,source⟩ := of_decide_eq_true small
    have tails : tail.toFinset⊆S := ih rest (fun p hp => off p (by simp [hp]))
    have qoff := off q (by simp)
    have inL : q∣u*(∏ p∈S,(1+p)) := by
      rcases source with ds | ⟨r,hr,dr⟩
      · exact (ds.trans seedD).mul_right _
      · exact (dr.trans (dvd_prod_of_mem (fun p : ℕ => 1+p) (tails hr))).mul_left _
    rw [E] at inL
    have inR := (external (a:=a) qp q2 qoff).dvd_of_dvd_mul_left inL
    obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp inR
    have qs : q∈S := ((Nat.prime_dvd_prime_iff_eq qp (hS p hp)).mp dv).symm ▸ hp
    simpa only [List.toFinset_cons,insert_subset_iff] using And.intro qs tails

theorem obstruction {a c b k t : ℕ} {S : Finset ℕ} {path : List ℕ} (core : 0<c)
    (hS : ∀ p∈S,p.Prime) (E : unitaryFactor (2^a*c)*(∏ p∈S,(1+p))=2*(2^a*c)*(∏ p∈S,p))
    (exponent : c.factorization 3=b*(2*k+1)) (valid : check b t path=true) :
    ∃ p∈insert t path.toFinset,p∣c := by
  classical
  by_contra! off
  obtain ⟨v,chains⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨pos,tp,t2,_,sq⟩ := of_decide_eq_true v
  have seedD := seed (a:=a) core pos exponent
  have sub := force hS E seedD path chains (fun p hp => off p (mem_insert_of_mem hp))
  have dv := sq.trans (mul_dvd_mul seedD (prod_dvd_prod_of_subset _ _ (fun p : ℕ => 1+p) sub))
  rw [E] at dv
  exact no_square hS tp (((external (a:=a) tp t2 (off t (mem_insert_self ..))).pow_left 2).dvd_of_dvd_mul_left dv)

private theorem nonthree {f : ℕ} (path : List ℕ) (v : chainOK f path=true) :
    ∀ p∈path.toFinset,p.Prime ∧ p≠3 := by
  induction path with
  | nil => simp
  | cons q tail ih =>
    obtain ⟨basic,rest⟩ := Bool.and_eq_true_iff.mp v
    obtain ⟨qp,_,q3,_⟩ := of_decide_eq_true basic
    intro p hp
    rcases (show p=q ∨ p∈tail.toFinset by simpa using hp) with rfl|h
    · exact ⟨qp,q3⟩
    · exact ih rest p h

theorem pure {a b k t : ℕ} {S : Finset ℕ} {path : List ℕ} (valid : check b t path=true)
    (hS : ∀ p∈S,p.Prime) :
    let c := 3^(b*(2*k+1))
    unitaryFactor (2^a*c)*(∏ p∈S,(1+p))≠2*(2^a*c)*(∏ p∈S,p) := by
  intro c E
  have exp : c.factorization 3=b*(2*k+1) := by simp [c,Nat.factorization_pow,Nat.prime_three.factorization_self]
  obtain ⟨p,mem,dv⟩ := obstruction (by positivity : 0<c) hS E exp valid
  obtain ⟨v,ch⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨_,tp,_,t3,_⟩ := of_decide_eq_true v
  have both : p.Prime ∧ p≠3 := by
    rcases mem_insert.mp mem with rfl|h
    · exact ⟨tp,t3⟩
    · exact nonthree path ch p h
  exact both.2 ((Nat.prime_dvd_prime_iff_eq both.1 Nat.prime_three).mp (both.1.dvd_of_dvd_pow dv))

#print axioms obstruction
#print axioms pure
end CoreChains
