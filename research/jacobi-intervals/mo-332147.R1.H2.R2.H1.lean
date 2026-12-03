import OMAReductions.R_mo_332147_R1_H2_R2

namespace JacobiIntervals

/-- At p = -1 modulo 8u, every odd u dividing p+1 is a quadratic residue. -/
theorem odd_kernel {u p : ℕ} (hu : Odd u) (hp : p % 8 = 7) (hd : u ∣ p+1) :
    jacobiSym (u : ℤ) p = 1 := by
  have hp4 : p % 4 = 3 := by omega
  have hop : Odd p := Nat.odd_iff.mpr (by omega)
  have hd' : (u : ℤ) ∣ (p : ℤ) + 1 := by exact_mod_cast hd
  have hmod : (p : ℤ) % (u : ℤ) = (-1 : ℤ) % (u : ℤ) :=
    Int.modEq_iff_dvd.mpr (by
      rw [show (-1 : ℤ) - (p : ℤ) = -((p : ℤ) + 1) by ring]
      exact dvd_neg.mpr hd')
  have hsym := jacobiSym.mod_left' hmod
  rw [jacobiSym.at_neg_one hu] at hsym
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hu) with h1 | h3
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hop, hsym,
      ZMod.χ₄_nat_one_mod_four h1]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 hp4, hsym,
      ZMod.χ₄_nat_three_mod_four h3]
    decide

/-- A single prime supplies both signs throughout either square class. -/
theorem both_signs {u s n p : ℕ} (hu : Odd u) (hs : 0 < s)
    (hn : n = u*s^2 ∨ n = 2*u*s^2) (hp : p.Prime) (hlt : n < p)
    (h8 : p % 8 = 7) (hd : u ∣ p+1) :
    jacobiSym (-(n : ℤ)) p = -1 ∧ jacobiSym (2*(n : ℤ)) p = 1 := by
  have hu0 := hu.pos
  have hsle : s ≤ s^2 := by nlinarith
  have hsp : s < p := by rcases hn with h | h <;> nlinarith
  have hc : s.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.le_of_dvd hs h).not_gt hsp)).symm
  have hsq : jacobiSym ((s : ℤ)^2) p = 1 := jacobiSym.sq_one' (by exact hc)
  have hop : Odd p := Nat.odd_iff.mpr (by omega)
  have ht : jacobiSym 2 p = 1 := by
    rw [jacobiSym.at_two hop, ZMod.χ₈_nat_mod_eight, h8]
    rfl
  have hbase := odd_kernel hu h8 hd
  have hn1 : jacobiSym (n : ℤ) p = 1 := by
    rcases hn with rfl | rfl <;>
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left, hsq, hbase,
        ht, mul_one]
  rw [jacobiSym.neg _ hop, ZMod.χ₄_nat_three_mod_four (by omega : p % 4 = 3),
    jacobiSym.mul_left, ht, hn1]
  decide

/-- If 2n-p is a nonzero square, the same p works in two classes modulo eight. -/
theorem square_offset {n p s : ℕ} (hp : p.Prime) (hs : 0 < s) (hlt : n < p)
    (heq : 2*n = p+s^2) (h8 : p % 8 = 5 ∨ p % 8 = 7) :
    jacobiSym (-(n : ℤ)) p = -1 ∧ jacobiSym (2*(n : ℤ)) p = 1 := by
  have hop : Odd p := Nat.odd_iff.mpr (by omega)
  have hsp : s < p := by nlinarith [sq_nonneg (s : ℤ)]
  have hc : s.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.le_of_dvd hs h).not_gt hsp)).symm
  have he : 2*(n : ℤ) = p+(s : ℤ)^2 := by exact_mod_cast heq
  have hright : jacobiSym (2*(n : ℤ)) p = 1 := by
    rw [he, jacobiSym.mod_left' (show ((p : ℤ)+(s : ℤ)^2) % p = (s : ℤ)^2 % p by simp)]
    exact jacobiSym.sq_one' (by exact hc)
  have hminus : jacobiSym (-2) p = -1 := by
    rw [jacobiSym.at_neg_two hop, ZMod.χ₈'_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have bridge : jacobiSym ((-2)*(2*(n : ℤ))) p = -1 := by
    rw [jacobiSym.mul_left, hminus, hright, mul_one]
  rw [show (-2)*(2*(n : ℤ)) = 4*(-(n : ℤ)) by ring, jacobiSym.mul_left,
    jacobiSym.at_four hop, one_mul] at bridge
  exact ⟨bridge, hright⟩

end JacobiIntervals

theorem OMA.solution : OMA.R_mo_332147_R1_H2_R2.H1 := by
  intro n p hp test
  obtain ⟨prime,lt,_⟩ := hp
  rcases test with ⟨h8,s,hs,eq⟩ | ⟨u,hu,⟨s,hs,eq⟩,h8,hd⟩
  · exact JacobiIntervals.square_offset prime hs lt eq h8
  · exact JacobiIntervals.both_signs hu hs eq prime lt h8 hd
