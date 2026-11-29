import OddRemainder
import Mathlib.Algebra.BigOperators.Associated

namespace OddSeedCofactor
/-- When the largest residue-two prime ℓ divides a to order at least e,
the remaining odd cofactor contains e distinct order witnesses. -/
theorem product_lower {n l e : ℕ} (hp : OddThreeBudget.Balanced n)
    (odd : Odd (padicValNat 2 n)) (one : n.factorization 3=1)
    (prime : l.Prime) (ol : Odd l) (rl : l%3=2)
    (div : l^e ∣ padicValNat 2 n)
    (maximal : ∀ q, q.Prime → q%3=2 → q∣padicValNat 2 n → q≤l) :
    (∏ i : Fin e, (l^(i.val+1)+1)) ≤
      n / (2^(padicValNat 2 n) * (2^(padicValNat 2 n)+1)) := by
  classical
  let b:=2^(padicValNat 2 n)
  let m:=n/(b*(b+1))
  have wit (i : Fin e) : ∃ q : ℕ, q.Prime ∧ q%3=2 ∧ l^(i.val+1)<q ∧
      orderOf (-2 : ZMod q)=l^(i.val+1) ∧ q∣m :=
    odd_remainder hp odd one prime ol rl ((pow_dvd_pow l i.isLt).trans div) maximal
  choose q pr res lower ord divides using wit
  have inj : Function.Injective q := by
    intro i j h
    have powers : l^(i.val+1)=l^(j.val+1) := (ord i).symm.trans
      ((congrArg (fun p : ℕ => orderOf (-2 : ZMod p)) h).trans (ord j))
    exact Fin.ext (Nat.succ_inj.mp (Nat.pow_right_injective prime.two_le powers))
  let S:=Finset.univ.image q
  have dv : (∏ p ∈ S,p) ∣ m := by
    apply Finset.prod_primes_dvd
    · intro p mem
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mem
      exact (pr i).prime
    · intro p mem
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mem
      exact divides i
  have bpos : 0<b := pow_pos (by decide) _
  have binary : b∣n := pow_padicValNat_dvd
  have cop : Nat.Coprime b (b+1) := by simp
  have joint := cop.mul_dvd_of_dvd_of_dvd binary (OddThreeBudget.seed_divides hp odd)
  have mp : 0<m := Nat.div_pos (Nat.le_of_dvd hp.2 joint) (Nat.mul_pos bpos (by omega))
  calc
    _ ≤ ∏ i : Fin e, q i := Finset.prod_le_prod' fun i _ => lower i
    _ = ∏ p ∈ S,p := (Finset.prod_image (f:=fun p : ℕ => p) (fun _ _ _ _ h => inj h)).symm
    _ ≤ m := Nat.le_of_dvd mp dv
#print axioms product_lower
end OddSeedCofactor
