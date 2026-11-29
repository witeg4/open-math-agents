import OMAReductions.R_Erdos1052_erdos_1052_R1
import Hit

namespace TernaryPrimePath
open Finset

/-- Ordinary primes reachable from the ternary seed by prime divisors of successors. -/
inductive Reach (j : ℕ) : ℕ → Prop
  | seed {q} (ordinary : q.Prime) (large : 5≤q) (divides : q∣3^j+1) : Reach j q
  | child {r q} (parent : Reach j r) (ordinary : q.Prime) (large : 5≤q)
      (divides : q∣r+1) : Reach j q

structure Model (j n : ℕ) : Prop where
  unit : Erdos1052.IsUnitaryPerfect n
  repeated : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3
  exp : 0<n.factorization 3
  hit : ∃ b, n.factorization 3=j*(2*b+1)

def term (n p : ℕ) := 1+p^(n.factorization p)

theorem ternary_member {j n} (m : Model j n) : 3∈n.primeFactors := by
  rw [←Nat.support_factorization,Finsupp.mem_support_iff]
  exact m.exp.ne'

theorem term_dvd {j n p} (m : Model j n) (mem : p∈n.primeFactors) : term n p∣2*n := by
  have h := dvd_prod_of_mem (term n) mem
  rw [show (∏ q∈n.primeFactors,term n q)=2*n from OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul m.unit] at h
  exact h

theorem simple_exp {j n q} (m : Model j n) (qp : q.Prime) (large : 5≤q)
    (mem : q∈n.primeFactors) : n.factorization q=1 := by
  have n0 := m.unit.2.ne'
  have pos := qp.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors mem)
  by_contra! bad
  have sq := (qp.pow_dvd_iff_le_factorization n0).mpr (show 2≤n.factorization q by omega)
  have := (m.repeated q).mp ⟨qp,by omega,sq⟩
  omega

theorem enter {j n q} (m : Model j n) (qp : q.Prime) (large : 5≤q) (dvd : q∣2*n) :
    q∈n.primeFactors := by
  have q2 : ¬q∣2 := fun d => (by omega : q≠2) ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d)
  exact Nat.mem_primeFactors.mpr ⟨qp,(qp.dvd_mul.mp dvd).resolve_left q2,m.unit.2.ne'⟩

theorem reach_mem {j n q} (m : Model j n) (h : Reach j q) :
    q∈n.primeFactors ∧ q.Prime ∧ 5≤q := by
  induction h with
  | @seed r qp large hd =>
    obtain ⟨b,hb⟩ := m.hit
    have step := hd.trans (TernaryPrimitiveLayer.hit_divides_seed hb)
    have ct : r∣term n 3 := by simpa only [term,Nat.add_comm] using step
    exact ⟨enter m qp large (ct.trans (term_dvd m (ternary_member m))),qp,large⟩
  | child par qp large hd ih =>
    obtain ⟨mem,pr,lower⟩ := ih
    have shift := term_dvd m mem
    rw [term,simple_exp m pr lower mem,pow_one,Nat.add_comm] at shift
    exact ⟨enter m qp large (hd.trans shift),qp,large⟩

/-- A donor number is the prime of its exact prime-power term. -/
inductive Source (j q : ℕ) : ℕ → Prop
  | seed (divides : q∣3^j+1) : Source j q 3
  | shift {r} (path : Reach j r) (divides : q∣r+1) : Source j q r

theorem source_term {j n q r} (m : Model j n) (h : Source j q r) :
    r∈n.primeFactors ∧ q∣term n r := by
  cases h with
  | seed hd =>
    obtain ⟨b,hb⟩ := m.hit
    exact ⟨ternary_member m,by simpa only [term,Nat.add_comm] using hd.trans (TernaryPrimitiveLayer.hit_divides_seed hb)⟩
  | shift path hd =>
    obtain ⟨mem,pr,low⟩ := reach_mem m path
    exact ⟨mem,by simpa only [term,simple_exp m pr low mem,pow_one,Nat.add_comm] using hd⟩

theorem no_square {j n q} (m : Model j n) (qp : q.Prime) (large : 5≤q) : ¬q^2∣2*n := by
  intro sq
  have q2 : ¬q∣2 := fun d => (by omega : q≠2) ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d)
  have cop := (qp.coprime_iff_not_dvd.mpr q2).pow_left 2
  have ns := cop.dvd_of_dvd_mul_left sq
  have := (m.repeated q).mp ⟨qp,by omega,ns⟩
  omega

theorem reject_square {j n q r} (m : Model j n) (qp : q.Prime) (large : 5≤q)
    (src : Source j (q^2) r) : False := by
  obtain ⟨mem,hd⟩ := source_term m src
  exact no_square m qp large (hd.trans (term_dvd m mem))

theorem reject_collision {j n q r s} (m : Model j n) (qp : q.Prime) (large : 5≤q)
    (diff : r≠s) (one : Source j q r) (two : Source j q s) : False := by
  obtain ⟨rm,rd⟩ := source_term m one
  obtain ⟨sm,sd⟩ := source_term m two
  have sub : ({r,s}:Finset ℕ)⊆n.primeFactors := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  have ds := Finset.prod_dvd_prod_of_subset _ _ (term n) sub
  simp only [Finset.prod_insert (show r∉({s}:Finset ℕ) by simpa using diff),Finset.prod_singleton] at ds
  rw [show (∏ q∈n.primeFactors,term n q)=2*n from OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul m.unit] at ds
  exact no_square m qp large (by simpa only [pow_two] using (Nat.mul_dvd_mul rd sd).trans ds)

end TernaryPrimePath
