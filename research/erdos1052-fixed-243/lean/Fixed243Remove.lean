import Fixed243Initial

/-! Cancelling the prescribed small primes and the distinguished seed prime. -/
namespace Fixed243Remove
open Finset Fixed243Initial

def known (R : ℕ) : Finset ℕ := {R,23,31,61,367}

theorem prod_known (R : ℕ) (big : 367<R) :
    (∏ p∈known R,p)=R*(23*31*61*367) := by
  have fresh : R∉({23,31,61,367}:Finset ℕ) := by simp; omega
  rw [known,prod_insert fresh]
  norm_num

theorem shift_known {R h : ℕ} (big : 367<R) (sr : shift R=3*h) :
    (∏ p∈known R,shift p)=(3*h)*(3*31*23) := by
  have fresh : R∉({23,31,61,367}:Finset ℕ) := by simp; omega
  rw [known,prod_insert fresh,sr]
  congr 1
  decide +kernel

theorem start {a R h : ℕ} {S : Finset ℕ} (big : 367<R) (sub : known R⊆S)
    (seed : R∣2^a+1) (sr : shift R=3*h)
    (eqn : (2^a+1)*61*(∏ p∈S,shift p)=243*(∏ p∈S,p)) :
    h*(∏ p∈S \ known R,shift p)∣(27*367)*(∏ p∈S \ known R,p) := by
  obtain ⟨v,ev⟩ := seed
  have shifts := prod_sdiff sub (f:=shift)
  have numbers := prod_sdiff sub (f:=fun p : ℕ => p)
  rw [ev,←shifts,←numbers,prod_known R big,shift_known big sr] at eqn
  refine ⟨v,?_⟩
  have nonzero : 0< (9*23*31*61)*R := by positivity
  apply Nat.eq_of_mul_eq_mul_left nonzero
  convert eqn.symm using 1 <;> ring

#print axioms start
end Fixed243Remove
