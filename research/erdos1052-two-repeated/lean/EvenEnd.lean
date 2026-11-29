import PrimeChecks
import PathChecks

namespace TwoCoreEvenEnd
open TwoCoreLedger TwoCoreRecords TwoCorePrimeTable TwoCoreData TwoCorePaths

theorem prime_sound : ∀ p,allowed p=true → p.Prime := by
  apply TwoCorePrimeTable.sound
  intro i hi
  exact TwoCoreSpan.sound PrimeChecks.certified i (Nat.zero_le _) (by simpa using hi)

theorem finite {n w z t j : ℕ} (m : Model n w z) (tg : 20≤t) (zd : z∣Nat.fermatNumber t)
    (res : z%3=2) (jj : j∈([2,4,8] : List ℕ)) (hit : ∃ k,n.factorization w=j*(2*k+1)) : False := by
  have wp := ((m.repeated w).mpr (Or.inl rfl)).1
  have lo:=m.wlo
  have hi:=m.whi
  have odd := (Nat.Prime.mod_two_eq_one_iff_ne_two wp).mpr (by omega)
  let i:=(w-2101)/2
  have eqn : 2101+2*i=w := by dsimp only [i]; omega
  have lim : i<11445 := by dsimp only [i]; omega
  have tab := TwoCoreSpan.sound PathChecks.certified i (Nat.zero_le _) (by simpa using lim)
  simp only [PathChecks.current,eqn,if_pos (TwoCorePrimeTable.trial_prime wp (by omega)),Bool.and_eq_true] at tab
  have period := fermat_period m tg zd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at jj
  rcases jj with rfl|rfl|rfl
  · exact rejects m res period hit prime_sound tab.1.1
  · exact rejects m res period hit prime_sound tab.1.2
  · exact rejects m res period hit prime_sound tab.2

#print axioms finite
end TwoCoreEvenEnd
