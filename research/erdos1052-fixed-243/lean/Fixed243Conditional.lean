import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Fixed243Start
import Fixed243Advance

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one two_dvd_of_isUnitaryPerfect)

set_option maxHeartbeats 1600000 in
theorem Fixed243Conditional.from_numeric (done : Fixed243Search.closed 66 4 Fixed243Search.first=true) :
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 2 ^ 33 ∣ padicValNat 2 n →
    padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 →
    ¬ 5503 ∣ n →
    (∀ p ∈ ({23, 31, 61, 367} : Finset ℕ), p ∣ n) →
    (∀ p ∈ (n.primeFactors.erase 2).erase 3, ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) →
    (∃ R ∈ (n.primeFactors.erase 2).erase 3,
      R % 3 = 2 ∧ 2 ^ 34 + 1 ≤ R ∧ R ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3) \ {23, 31, 61, 367, R},
        (q + 1).factorization 3 ≤ 3) →
    padicValNat 2 n ≤ A := by
  refine ⟨0, fun n hn hsq hf3 h233 h117 h5503 hforced hsat hR_ex => False.elim ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have h3n : 3 ∣ n := by
    have := (hsq 3).mpr rfl
    exact dvd_trans (dvd_pow_self 3 (by decide)) this.2.2
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    have hpos : 0 < n.factorization r := Nat.Prime.factorization_pos_of_dvd hrp hn0 hrd
    have hle : n.factorization r ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ n.factorization r := by omega
      have hsq_r : r ^ 2 ∣ n := (pow_dvd_pow r hge2).trans (Nat.ordProj_dvd n r)
      exact hr3 ((hsq r).mp ⟨hrp, hr2, hsq_r⟩)
    omega
  obtain ⟨hP_raw, E_raw⟩ := kernel_balance_one hn h3mem (by norm_num) hs
  have hPeq : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) =
      (n.primeFactors.erase 2).erase 3 := by
    ext x; simp [and_comm]
  rw [hPeq] at hP_raw E_raw
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [hf2, hf3] at E_raw
  have E : (2 ^ padicValNat 2 n + 1) * 244 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 243 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, p := by
    simpa only [show 1 + 3 ^ 5 = 244 by norm_num, show 3 ^ 5 = 243 by norm_num] using E_raw
  set P := (n.primeFactors.erase 2).erase 3 with hPdef
  set m := padicValNat 2 n with hmdef
  have h2n : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have hm_pos : 0 < m := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact one_le_padicValNat_of_dvd hn0 h2n
  have hm33 : 2 ^ 33 ≤ m := Nat.le_of_dvd hm_pos h233
  obtain ⟨R, hRP, hRmod, hRbig, hRdvd, hRsum⟩ := hR_ex
  have hRp : R.Prime := (hP_raw R hRP).1
  have memP : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → (p ∈ P ↔ p ∣ n) := fun p hp hp2 hp3 => by
    simp only [P, Finset.mem_erase, Nat.mem_primeFactors]
    exact ⟨fun h => h.2.2.2.1, fun hd => ⟨hp3, hp2, hp, hd, hn0⟩⟩
  have h23P : 23 ∈ P := (memP 23 (by norm_num) (by norm_num) (by norm_num)).mpr (hforced 23 (by decide))
  have h31P : 31 ∈ P := (memP 31 (by norm_num) (by norm_num) (by norm_num)).mpr (hforced 31 (by decide))
  have h61P : 61 ∈ P := (memP 61 (by norm_num) (by norm_num) (by norm_num)).mpr (hforced 61 (by decide))
  have h367P : 367 ∈ P := (memP 367 (by norm_num) (by norm_num) (by norm_num)).mpr (hforced 367 (by decide))
  have req : Fixed243Remove.known R⊆P := by
    intro p hp
    simp only [Fixed243Remove.known, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
  have no5503 : 5503∉P := fun hp =>
    h5503 ((memP 5503 (by norm_num) (by norm_num) (by norm_num)).mp hp)
  obtain ⟨w⟩ := Fixed243Start.from_balance hP_raw (by simp [P]) no5503 req
    (by norm_num at hm33; omega) h233 hRbig hRmod hRdvd E
  exact Fixed243Advance.contradiction (k:=2) w rfl (by decide) done
