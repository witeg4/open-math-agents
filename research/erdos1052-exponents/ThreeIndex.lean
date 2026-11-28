import CyclotomicEight

namespace ThreeIndex
open Polynomial Finset

/-- Among squarefree indices, only 1 and 3 can produce the exceptional root 3. -/
theorem erase_empty (S : Finset ℕ) (pr : ∀ p∈S,p.Prime)
    (hit : (3:ℤ)∣CyclotomicEight.value (∏ p∈S,p)) : S.erase 3=∅ := by
  classical
  let e := ∏ p∈S.erase 3,p
  have primeList : e.primeFactors=S.erase 3 := Nat.primeFactors_prod fun p hp =>
    pr p (mem_of_mem_erase hp)
  have epos : 0<e := prod_pos fun p hp => (pr p (mem_of_mem_erase hp)).pos
  have no3 : ¬3∣e := by
    intro dv
    have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,dv,epos.ne'⟩
    rw [primeList] at mem
    exact notMem_erase _ _ mem
  have no6 : ¬3∣2*e := fun dv => (Nat.prime_three.dvd_mul.mp dv).elim (by decide) no3
  let _ : NeZero ((2*e:ℕ):ZMod 3) := ⟨fun z => no6 ((ZMod.natCast_eq_zero_iff _ _).mp z)⟩
  let k : ℕ := if 3∈S then 1 else 0
  have idx : 2*(∏ p∈S,p)=3^k*(2*e) := by
    by_cases mem : 3∈S
    · have decomp : 3*e=∏ p∈S,p := mul_prod_erase S id mem
      simp only [k,if_pos mem,pow_one]
      rw [← decomp]
      ring
    · simp [k,mem,e,erase_eq_of_notMem mem]
  have root : (cyclotomic (3^k*(2*e)) (ZMod 3)).IsRoot 2 := by
    rw [← idx]
    change (cyclotomic (2*(∏ p∈S,p)) (ZMod 3)).eval 2=0
    have lift := Polynomial.eval_intCast_map (Int.castRingHom (ZMod 3)) (cyclotomic (2*(∏ p∈S,p)) ℤ) 2
    rw [Polynomial.map_cyclotomic_int] at lift
    simpa using lift.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hit)
  have prim : IsPrimitiveRoot (2:ZMod 3) (2*e) :=
    isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp root
  have o := prim.eq_orderOf
  have ord : orderOf (2:ZMod 3)=2 := orderOf_eq_prime (by decide) (by decide)
  rw [ord] at o
  rw [← primeList,show e=1 by omega]
  simp

#print axioms erase_empty
end ThreeIndex
