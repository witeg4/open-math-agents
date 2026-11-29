import Fixed
import Inverse
namespace CeilingRuns

theorem active_image {y : ℕ} (hy : 0<y) (h3 : 3∣y) (active : 3∣turn y) : turn y%5=1 := by
  have first:=composite_five hy h3
  have lo:=strip_bound y
  have pos : 0<strip y-1 := by omega
  have second : 3∣strip y-1 := by
    by_contra no
    have same : turn y=strip y := by
      rw [turn,strip_idle no]
      omega
    exact strip_nondvd hy (same ▸ active)
  have more:=composite_five pos second
  unfold turn
  omega

theorem core_progression {y : ℕ} (hy : 0<y) (h3 : 3∣y) (par : Even y) (a : 3∣turn y) :
    turn y%30=6 := by
  have h5:=active_image hy h3 a
  have h2:=preserves_even y hy par
  rw [Nat.even_iff] at h2
  omega

theorem core_injective {y z : ℕ} (yc : y%30=6) (zc : z%30=6) (h : turn y=turn z) : y=z :=
  no_merge (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h

end CeilingRuns
