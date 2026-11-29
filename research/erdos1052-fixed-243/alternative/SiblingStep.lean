import SiblingBase
namespace OMA.P_Erdos1052_z3_e5_fermat33_part2


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2 (zmod_zero_iff_dvd factorization_prod_three)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.




/-- A prime factor `R` of `2 ^ m + 1` with `2 ^ 33 ∣ m` is `1` modulo `2 ^ 34`. -/
theorem root_mod {m R : ℕ} (hd33 : 2 ^ 33 ∣ m) (hR : R.Prime) (hR2 : R ≠ 2)
    (hRd : R ∣ 2 ^ m + 1) : R % 2 ^ 34 = 1 := by
  obtain ⟨t, rfl⟩ := hd33
  set x : ZMod R := (2 : ZMod R) ^ t
  have hz0 : ((2 ^ (2 ^ 33 * t) + 1 : ℕ) : ZMod R) = 0 := zmod_zero_iff_dvd.mpr hRd
  push_cast at hz0
  have hx33_zero : x ^ (2 ^ 33) + 1 = 0 := by
    dsimp [x]
    rw [← pow_mul, mul_comm t _]
    exact hz0
  have hx33 : x ^ (2 ^ 33) = -1 := eq_neg_of_add_eq_zero_left hx33_zero
  have hx34 : x ^ (2 ^ 34) = 1 := by
    rw [show (2 : ℕ) ^ 34 = 2 ^ 33 * 2 from by norm_num, pow_mul, hx33]
    norm_num
  have hord_dvd : orderOf x ∣ 2 ^ 34 := orderOf_dvd_of_pow_eq_one hx34
  have hord_ndvd : ¬ orderOf x ∣ 2 ^ 33 := by
    intro hd
    have hx1 : x ^ (2 ^ 33) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have h2z : ((2 : ℕ) : ZMod R) = 0 := by
      rw [hx1] at hx33_zero
      exact_mod_cast hx33_zero
    have hR_dvd_2 : R ∣ 2 := zmod_zero_iff_dvd.mp h2z
    exact hR2 ((Nat.prime_dvd_prime_iff_eq hR Nat.prime_two).mp hR_dvd_2)
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hj34 : j = 34 := by
    by_contra hj_ne
    have hj33 : j ≤ 33 := by omega
    exact hord_ndvd (hj_eq ▸ pow_dvd_pow 2 hj33)
  have hord_eq : orderOf x = 2 ^ 34 := hj_eq.trans (hj34 ▸ rfl)
  have hcop2R : (2 : ℕ).Coprime R := ((Nat.coprime_primes hR Nat.prime_two).mpr hR2).symm
  have hflt_mod : 2 ^ (R - 1) ≡ 1 [MOD R] := by
    rw [← Nat.totient_prime hR]
    exact Nat.ModEq.pow_totient hcop2R
  have hflt_z : ((2 ^ (R - 1) : ℕ) : ZMod R) = ((1 : ℕ) : ZMod R) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hflt_mod
  push_cast at hflt_z
  have hx_rm1 : x ^ (R - 1) = 1 := by
    dsimp [x]
    rw [← pow_mul, mul_comm t (R - 1), pow_mul, hflt_z, one_pow]
  have hdvd_rm1 : 2 ^ 34 ∣ R - 1 := hord_eq ▸ orderOf_dvd_of_pow_eq_one hx_rm1
  have hR1 := hR.one_lt
  obtain ⟨k, hk⟩ := hdvd_rm1
  have e : R = 2 ^ 34 * k + 1 := by omega
  rw [e, Nat.mul_add_mod]
  norm_num

theorem step_from_search (excluded : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m → St P [367,23,31,61] [5503,3] 3 → False) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2.H2 := by
  refine ⟨63, fun n h hS he h33 _ c5503 known _ hRex => ?_⟩
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  have knownMem (p : ℕ) (mem : p ∈ ({23,31,61,367} : Finset ℕ)) (prime : p.Prime)
      (n2 : p≠2) (n3 : p≠3) :
      p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨n2,Nat.mem_primeFactors.mpr
      ⟨prime,known p mem,hn0⟩⟩,by simpa using n3⟩
  have h23P := knownMem 23 (by decide) (by norm_num) (by decide) (by decide)
  have h367P := knownMem 367 (by decide) (by norm_num) (by decide) (by decide)
  have h5503P : 5503 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun hq => c5503 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1))
  obtain ⟨R, hRQ, -, -, hRd, hsum⟩ := hRex
  have hRpf : R ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hRQ)
  have hRp : R.Prime := Nat.prime_of_mem_primeFactors hRpf
  have hR2 : R ≠ 2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hRQ)).1
  have hRmod : R % 2 ^ 34 = 1 := root_mod h33 hRp hR2 hRd
  have hRbud : ∀ T : Finset ℕ, T ⊆ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) →
      (∀ x ∈ T, x % 2 ^ 34 ≠ 1) → ¬ 3 ^ 5 ∣ ∏ x ∈ T, (x + 1) := by
    intro T hT hTm hd
    have hnz : ∀ x ∈ T, x + 1 ≠ 0 := fun x _ => Nat.succ_ne_zero x
    have hprod0 : (∏ x ∈ T, (x + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hnz
    have h5 : 5 ≤ (∏ x ∈ T, (x + 1)).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hprod0).mp hd
    rw [factorization_prod_three T (fun x => x + 1) hnz] at h5
    have hsubT : T ⊆ (((n.primeFactors.erase 2).erase 3) \ {23, 31, 61, 367, R}) ∪ {23, 31, 61, 367} := by
      intro x hx
      have hxP := hT hx
      have hx3 : x ≠ 3 := fun e => (Finset.mem_filter.mp hxP).2 (Finset.mem_singleton.mpr e)
      have hxQ : x ∈ (n.primeFactors.erase 2).erase 3 :=
        Finset.mem_erase.mpr ⟨hx3, (Finset.mem_filter.mp hxP).1⟩
      have hxR : x ≠ R := fun e => hTm x hx (by rw [e]; exact hRmod)
      by_cases h23 : x = 23
      · exact Finset.mem_union_right _ (by simp [h23])
      by_cases h367 : x = 367
      · exact Finset.mem_union_right _ (by simp [h367])
      by_cases h31 : x = 31
      · exact Finset.mem_union_right _ (by simp [h31])
      by_cases h61 : x = 61
      · exact Finset.mem_union_right _ (by simp [h61])
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxQ, by simp [h23, h31, h61, h367, hxR]⟩)
    have h1 := Finset.sum_le_sum_of_subset (f := fun x => (x + 1).factorization 3) hsubT
    have h2 := Finset.sum_union_inter (s₁ := ((n.primeFactors.erase 2).erase 3) \ {23, 31, 61, 367, R})
      (s₂ := ({23, 31, 61, 367} : Finset ℕ)) (f := fun x => (x + 1).factorization 3)
    have h3 : ∑ x ∈ ({23,31,61,367} : Finset ℕ), (x + 1).factorization 3 = 1 := by
      decide +kernel
    omega
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P
    at hP E h3P h23P h367P h5503P hRbud
  generalize padicValNat 2 n = m at E hm
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) (by norm_num)) E
  have h61d : 61 ∣ 1 + 3 ^ 5 := by norm_num
  have h61P := S7 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
  have h31P := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61P (by norm_num)
  have hled : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 5 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) := by
      have e : (3 : ℕ) ^ 5 * 3 = 3 ^ 6 := by norm_num
      rw [e]
      exact hd.mul_left _
    rw [E] at h1
    have h2 : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p := by ring
      rw [e]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 5 : ℕ) = 244 := by norm_num
  have e2 : (3 ^ 5 : ℕ) = 243 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
      led := hled
      hR := hRbud
      hm := hm }
  refine excluded C ⟨fun x hx => ?_, by decide +kernel, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z3_e5_fermat33_part2
