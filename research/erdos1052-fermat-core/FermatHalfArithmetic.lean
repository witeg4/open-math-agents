import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic
namespace FermatHalfArithmetic
def half (q : ℕ) := (1+q)/2
def shift (q : ℕ) := ordCompl[2] (1+q)

/-- A large root has q=8j+1, and its prime half also has an odd half-successor. -/
theorem twice_half {q a : ℕ} (prime : q.Prime) (odd : q≠2)
    (index : 1≤a.factorization 2) (fermat : q∣2^(2^a.factorization 2)+1)
    (large : 5<half q) : 1+half q=2*shift (half q) ∧ 1<shift (half q) := by
  have two : 2≤a.factorization 2 := by
    by_contra! low
    have eq : a.factorization 2=1 := by omega
    rw [eq] at fermat
    norm_num at fermat
    have := Nat.le_of_dvd (by decide : 0<5) fermat
    unfold half at large
    omega
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt prime odd fermat
  obtain ⟨t,ht⟩ : ∃ t,a.factorization 2=t+2 := ⟨a.factorization 2-2,by omega⟩
  rw [ht] at hj
  have form : q=8*(j*2^t)+1 := by rw [hj]; simp only [pow_succ]; ring
  have split : 1+half q=2^1*(2*(j*2^t)+1) := by unfold half; omega
  have simplify : shift (half q)=2*(j*2^t)+1 := by
    unfold shift
    rw [split,Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
    apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
    exact Or.inr (by omega)
  rw [simplify]
  constructor <;> omega

theorem unary_residue {q p z : ℕ} (qp : q.Prime) (pp : p.Prime) (zp : z.Prime)
    (large : 5<z) (parent : 1+q=2*p) (child : 1+p=2*z)
    (three : z%3=1) (five : ¬5∣1+z) : z%15=1 := by
  have no (n : ℕ) (pr : n.Prime) (big : 5<n) : ¬5∣n := by
    intro h
    rcases (Nat.dvd_prime pr).mp h with h|h <;> omega
  have nq:=no q qp (by omega)
  have np:=no p pp (by omega)
  have nz:=no z zp large
  have decomp := Nat.mod_add_div z 15
  have rbound := Nat.mod_lt z (by decide : 0<15)
  have remainder : (z%15)%3=1 := by
    rw [Nat.mod_mod_of_dvd z (by decide : 3∣15)]
    exact three
  have cases : z%15=1 ∨ z%15=4 ∨ z%15=7 ∨ z%15=10 ∨ z%15=13 := by omega
  rcases cases with h|h|h|h|h
  · exact h
  · exact (five ⟨3*(z/15)+1,by omega⟩).elim
  · exact (nq ⟨12*(z/15)+5,by omega⟩).elim
  · exact (nz ⟨3*(z/15)+2,by omega⟩).elim
  · exact (np ⟨6*(z/15)+5,by omega⟩).elim

#print axioms twice_half
#print axioms unary_residue
end FermatHalfArithmetic
