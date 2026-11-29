import Fixed243Potential

/-! A geometric product bound for every Mersenne terminal above a dyadic cutoff. -/
namespace Fixed243Terminals
open Finset Fixed243Potential

def geom (L : ℕ) : ℚ≥0 := 1+2/((L-2 : ℕ) : ℚ≥0)

theorem geom_one (L : ℕ) : 1≤geom L :=
  le_add_of_nonneg_right (by positivity)

theorem twice {L : ℕ} (large : 3≤L) : geom (2*L)*geom (2*L) ≤ geom L := by
  obtain ⟨z,rfl⟩ : ∃ z,L=z+3 := ⟨L-3,by omega⟩
  unfold geom
  rw [show 2*(z+3)-2=2*z+4 by omega,show z+3-2=z+1 by omega]
  push_cast
  field_simp
  ring_nf
  gcongr <;> norm_num

theorem first {L p e k : ℕ} (form : L=2^k) (big : L≤p) (size : 3≤L)
    (endpt : p+1=2^e) : 2*L≤p+1 ∧ cap p ≤ geom (2*L) := by
  have less : 2^k < (2:ℕ)^e := form ▸ endpt ▸ Nat.lt_succ_of_le big
  have ek : k < e := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp less
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤e by omega)
  rw [pow_succ,←form,←endpt] at bound
  refine ⟨by omega,?_⟩
  have cmp := cap_mono (by omega : 2≤2*L-1) (by omega : 2*L-1≤p)
  simpa [cap,geom,show 2*L-1-1=2*L-2 by omega] using cmp

theorem bound {T : Finset ℕ} {L k : ℕ} (form : L=2^k) (size : 3≤L)
    (terminal : ∀ p∈T,∃ e,p+1=2^e) (big : ∀ p∈T,L≤p) :
    (∏ p∈T,cap p) ≤ geom L := by
  classical
  induction h : T.card using Nat.strong_induction_on generalizing T L k with
  | h n ih =>
    by_cases nonempty : T.Nonempty
    · let p:=T.min' nonempty
      have hp : p∈T := min'_mem ..
      obtain ⟨e,he⟩ := terminal p hp
      have ⟨two,price⟩ := first form (big p hp) size he
      have later (q : ℕ) (hq : q∈T.erase p) : 2*L≤q := by
        have low := min'_le T q (mem_of_mem_erase hq)
        have diff := ne_of_mem_erase hq
        change p≤q at low
        omega
      have subform : 2*L=2^(k+1) := by rw [form,pow_succ]; ring
      have fewer : (T.erase p).card<n := by rw [←h]; exact card_erase_lt_of_mem hp
      have rest := ih _ fewer subform (by omega : 3≤2*L)
        (fun q hq => terminal q (mem_of_mem_erase hq)) later rfl
      rw [←mul_prod_erase T cap hp]
      exact (mul_le_mul' price rest).trans (twice size)
    · simpa [not_nonempty_iff_eq_empty.mp nonempty] using geom_one L

#print axioms bound
end Fixed243Terminals
