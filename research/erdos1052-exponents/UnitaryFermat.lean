import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.Tactic

/-! Transfer the factor 974849 of F₁₁ to every exceptional odd prime
7 ≤ z < 2100. The factor chain already appears in adammcarter's
sibling reduction for exceptional prime 3 (`k18_d2048`). -/
namespace UnitaryFermat
open Finset

private lemma component {n p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (pm : p∈n.primeFactors) : 1+p^n.factorization p ∣ 2*n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect]
  exact dvd_prod_of_mem _ pm

/-- A prime successor with an ordinary repeated prime factor cannot be a
simple component in a number with one repeated odd prime z. -/
theorem forbidden_factor {n z p r : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ u, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=z)
    (hp : p.Prime) (p2 : p≠2) (pz : p≠z) (hr : r.Prime) (r2 : r≠2) (rz : r≠z)
    (square : r^2∣1+p) : ¬p∣n := by
  intro pn
  have pm := Nat.mem_primeFactors.mpr ⟨hp,pn,perfect.2.ne'⟩
  have pos := hp.factorization_pos_of_dvd perfect.2.ne' pn
  have one : n.factorization p=1 := by
    by_contra ne
    have large : 2≤n.factorization p := by omega
    let _ : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp] at large
    exact pz ((only p).mp ⟨hp,p2,(padicValNat_dvd_iff_le perfect.2.ne').mpr large⟩)
  have factor := component perfect pm
  rw [one,pow_one] at factor
  have not2 : ¬r∣2 := fun h ↦ r2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hr.ne_one)
  have cop : Nat.Coprime (r^2) 2 := (hr.coprime_iff_not_dvd.mpr not2).pow_left _
  exact rz ((only r).mp ⟨hr,r2,cop.dvd_of_dvd_mul_left (square.trans factor)⟩)

/-- In the H4 range the 11th dyadic layer is excluded even for z=743. -/
theorem no_F11_layer {n z : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ u, u.Prime ∧ u≠2 ∧ u^2∣n ↔ u=z) (lo : 7≤z) (hi : z<2100) :
    padicValNat 2 n % 4096 ≠ 2048 := by
  intro rem
  let m := padicValNat 2 n
  have d := Nat.mod_add_div m 4096
  change m%4096=2048 at rem
  rw [rem] at d
  let v := 2*(m/4096)+1
  have odd : Odd v := ⟨m/4096,rfl⟩
  have eq : m=2048*v := by dsimp [v]; omega
  have base : 974849∣2^2048+1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char
  have divides : 974849∣2^m+1 := by
    rw [eq,pow_mul]
    exact base.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^2048) 1)
  have two : 2∣n := by
    by_contra no
    have zero := Nat.factorization_eq_zero_of_not_dvd no
    rw [Nat.factorization_def _ Nat.prime_two] at zero
    change m=0 at zero; omega
  have member : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,perfect.2.ne'⟩
  have link := component perfect member
  rw [Nat.factorization_def _ Nat.prime_two,add_comm] at link
  have cop : Nat.Coprime 974849 2 := by decide
  have pn : 974849∣n := cop.dvd_of_dvd_mul_left (divides.trans link)
  exact forbidden_factor (p:=974849) (r:=5) perfect only (by norm_num) (by decide)
    (by omega) (by decide) (by decide) (by omega) (by norm_num) pn

#print axioms no_F11_layer
end UnitaryFermat
