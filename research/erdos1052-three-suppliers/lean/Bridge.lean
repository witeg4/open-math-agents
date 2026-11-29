import Loads
import Cubic

namespace MultiSupplier
open Finset OMA.R_Erdos1052_erdos_1052_R2

theorem cubic_successor {n q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (large : 5≤q) (qm : q∈n.primeFactors) (ex : n.factorization q=3) :
    ∃ s∈n.primeFactors, 3<s ∧ s∣q^3+1 ∧ 6∣s-1 ∧ orderOf (q:ZMod s)=6 := by
  obtain ⟨s,sp,sbig,sd,orddiv,ord⟩ := MultiCubic.outgoing large
  obtain ⟨npos,prod⟩ := sum_udiv_of_isUnitaryPerfect unit
  rw [sum_udiv_eq_prod npos.ne'] at prod
  have one : s∣1+q^n.factorization q := by simpa [ex,Nat.add_comm] using sd
  have all := one.trans (dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) qm)
  rw [prod] at all
  have sn : s∣n := (sp.dvd_mul.mp all).resolve_left (fun d => by
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega)
  exact ⟨s,Nat.mem_primeFactors.mpr ⟨sp,sn,npos.ne'⟩,sbig,sd,orddiv,ord⟩
end MultiSupplier
