import WindowChecks
import CrossSeed

namespace CrossWindow

theorem unique_small {z t : ℕ} (pr : z.Prime) (lo : 54525953≤z)
    (res : z%3=2) (tz : 20≤t) (fd : z∣Nat.fermatNumber t)
    (except : t≠36) (small : z < 2^42) : z=167772161 := by
  apply TwoCoreFermatWindow.only pr lo res tz fd except small
  intro i h
  exact TwoCoreSpan.sound WindowChecks.certified i (Nat.zero_le _) h

theorem lower {n w z k t : ℕ} (m : TwoCoreLedger.Model n w z) (odd : Odd k)
    (ex : n.factorization z=2*k) (lo : 54525953≤z) (res : z%3=2) (tz : 20≤t)
    (fd : z∣Nat.fermatNumber t) (except : t≠36) : 2^42≤z := by
  by_contra! small
  have zp := ((m.repeated z).mpr (Or.inr rfl)).1
  exact CrossSeed.exclude_small_root m odd ex (unique_small zp lo res tz fd except small)
#print axioms lower
end CrossWindow
