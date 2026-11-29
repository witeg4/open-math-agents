import CrossSeedPrimes
import Forcing

namespace CrossSeed
set_option maxRecDepth 30000
open TwoCoreLedger TwoCoreBand

theorem two_bases {n w z s : ℕ} (m : Model n w z) (odd : Odd (n.factorization w))
    (sp : 1≤ s) (div : 2^(s+1)∣w-1) : (w=7933 ∨ w=16381) ∧ s=1 := by
  have ds : 4∣w-1 := (pow_dvd_pow 2 (by omega : 2≤ s+1)).trans div
  have choices := odd_band m odd
  simp only [candidates,List.mem_cons,List.not_mem_nil,or_false] at choices
  have keep : w=7933 ∨ w=16381 := by rcases choices with h|h|h|h|h <;> omega
  refine ⟨keep,?_⟩
  by_contra! ne
  have h8 : 8∣w-1 := (pow_dvd_pow 2 (by omega : 3≤ s+1)).trans div
  rcases keep with rfl|rfl <;> norm_num at h8

theorem exclude_small_root {n w z k : ℕ} (m : Model n w z) (odd : Odd k)
    (ex : n.factorization z=2*k) : z≠167772161 := by
  rintro rfl
  have ⟨zp,_,sq⟩ := (m.repeated 167772161).mpr (Or.inr rfl)
  have zm := support m zp ((dvd_pow_self 167772161 (by decide : 2≠0)).trans sq)
  have sd : 167772161^2+1∣component n 167772161 := by
    simpa only [component,ex,pow_mul,one_pow,Nat.add_comm] using
      odd.nat_add_dvd_pow_add_pow (x:=167772161^2) (y:=1)
  have q := CrossSeedPrimes.first
  have r := CrossSeedPrimes.second
  have wmax := m.whi
  have qm := odd_enters m q (by decide) (((by decide : 14073749003304961∣167772161^2+1).trans sd).trans (component_dvd m zm))
  have qs := successor m q (by decide) (by omega) (by decide) qm
  have divR : 7036874501652481∣component n 14073749003304961 := qs ▸ (by decide)
  have rm := odd_enters m r (by decide) (divR.trans (component_dvd m qm))
  have rs := successor m r (by decide) (by omega) (by decide) rm
  have divP : 911∣component n 7036874501652481 := rs ▸ (by decide)
  have pm := odd_enters m (by decide : Nat.Prime 911) (by decide) (divP.trans (component_dvd m rm))
  have bad := m.below 911 (by decide) (Nat.dvd_of_mem_primeFactors pm) (by decide)
  omega
#print axioms two_bases
#print axioms exclude_small_root
end CrossSeed
