import Paired
import Envelope

namespace EightBridge
open Finset EightPair

theorem four_from_pair {S : Finset ℕ} {k p : ℕ}
    (w : 65537 ∈ S)
    (mass : (5001/5000:ℚ) < ∏ z∈S,(1+5/(z:ℚ)))
    (forced : ∀ q : ℕ, q.Prime → q ≠ 2 → q%3=2 →
      q ∣ 65537^(2^k)+1 → 94465 < q → q∈S)
    (pr : p.Prime) (pb : 94465 < p) (rp : p%3=2)
    (rN : ((65537^(2^k)+1)/2)%3=1)
    (even : 2 ∣ 65537^(2^k)+1)
    (odd : Odd ((65537^(2^k)+1)/2))
    (pd : p ∣ (65537^(2^k)+1)/2) (ps : ¬p^2 ∣ (65537^(2^k)+1)/2)
    (table : (List.range (94465/2^(k+1)+1)).all (clears k 94465)=true) :
    4 ≤ S.card := by
  have half : (65537^(2^k)+1)/2 ∣ 65537^(2^k)+1 := Nat.div_dvd_of_dvd even
  obtain ⟨s,sp,sd,sr,sn⟩ := paired rN rp pd ps
  have s2 : s ≠ 2 := by
    rintro rfl
    exact odd.not_two_dvd_nat sd
  have sb := no_small sp s2 sr (sd.trans half) table
  exact EightEnvelope.at_most_three w (forced p pr (by omega) rp (pd.trans half) pb)
    (forced s sp s2 sr (sd.trans half) sb) (Ne.symm sn) pb sb mass
end EightBridge
