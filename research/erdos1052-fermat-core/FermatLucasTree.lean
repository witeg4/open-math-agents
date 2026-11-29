import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic

namespace FermatLucasTree

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

theorem from_list {n : ℕ} (a : ZMod n) (ls : List ℕ) (D : Finset ℕ)
    (prod : n-1=ls.prod) (sub : ls.toFinset⊆D) (full : a^(n-1)=1)
    (test : ∀ p∈D,p.Prime ∧ a^((n-1)/p)≠1) : n.Prime := by
  apply lucas_primality n a full
  intro q qp qd
  rw [prod] at qd
  obtain ⟨p,pm,div⟩ := qp.prime.dvd_prod_iff.mp qd
  obtain ⟨pr,neq⟩ := test p (sub (List.mem_toFinset.mpr pm))
  exact (Nat.prime_dvd_prime_iff_eq qp pr).mp div ▸ neq

theorem p2 : Nat.Prime 2 := by
  norm_num

theorem p3 : Nat.Prime 3 := by
  norm_num

theorem p5 : Nat.Prime 5 := by
  norm_num

theorem p7 : Nat.Prime 7 := by
  norm_num

theorem p11 : Nat.Prime 11 := by
  norm_num

theorem p13 : Nat.Prime 13 := by
  norm_num

theorem p17 : Nat.Prime 17 := by
  norm_num

theorem p19 : Nat.Prime 19 := by
  norm_num

theorem p23 : Nat.Prime 23 := by
  norm_num

theorem p37 : Nat.Prime 37 := by
  norm_num

theorem p41 : Nat.Prime 41 := by
  norm_num

theorem p47 : Nat.Prime 47 := by
  norm_num

theorem p53 : Nat.Prime 53 := by
  norm_num

theorem p61 : Nat.Prime 61 := by
  norm_num

theorem p67 : Nat.Prime 67 := by
  norm_num

theorem p71 : Nat.Prime 71 := by
  norm_num

theorem p73 : Nat.Prime 73 := by
  norm_num

theorem p89 : Nat.Prime 89 := by
  norm_num

theorem p107 : Nat.Prime 107 := by
  norm_num

theorem p127 : Nat.Prime 127 := by
  norm_num

theorem p131 : Nat.Prime 131 := by
  norm_num

theorem p137 : Nat.Prime 137 := by
  norm_num

theorem p139 : Nat.Prime 139 := by
  norm_num

theorem p149 : Nat.Prime 149 := by
  norm_num

theorem p191 : Nat.Prime 191 := by
  norm_num

theorem p347 : Nat.Prime 347 := by
  norm_num

theorem p389 : Nat.Prime 389 := by
  norm_num

theorem p419 : Nat.Prime 419 := by
  norm_num

theorem p467 : Nat.Prime 467 := by
  norm_num

theorem p487 : Nat.Prime 487 := by
  norm_num

theorem p499 : Nat.Prime 499 := by
  norm_num

theorem p523 : Nat.Prime 523 := by
  norm_num

theorem p577 : Nat.Prime 577 := by
  norm_num

theorem p743 : Nat.Prime 743 := by
  norm_num

theorem p997 : Nat.Prime 997 := by
  norm_num

theorem p1153 : Nat.Prime 1153 := by
  norm_num

theorem p1297 : Nat.Prime 1297 := by
  norm_num

theorem p1523 : Nat.Prime 1523 := by
  norm_num

theorem p1609 : Nat.Prime 1609 := by
  norm_num

theorem p1867 : Nat.Prime 1867 := by
  norm_num

theorem p1933 : Nat.Prime 1933 := by
  norm_num

theorem p1993 : Nat.Prime 1993 := by
  norm_num

theorem p1997 : Nat.Prime 1997 := by
  norm_num

theorem p2539 : Nat.Prime 2539 := by
  norm_num

theorem p3079 : Nat.Prime 3079 := by
  norm_num

theorem p3467 : Nat.Prime 3467 := by
  norm_num

theorem p3733 : Nat.Prime 3733 := by
  norm_num

theorem p5779 : Nat.Prime 5779 := by
  norm_num

theorem p5821 : Nat.Prime 5821 := by
  norm_num

theorem p7937 : Nat.Prime 7937 := by
  norm_num

theorem p13291 : Nat.Prime 13291 := by
  norm_num

theorem p33629 : Nat.Prime 33629 := by
  norm_num

theorem p173647 : Nat.Prime 173647 := by
  norm_num

theorem p191831 : Nat.Prime 191831 := by
  norm_num

theorem p235013 : Nat.Prime 235013 := by
  norm_num

theorem p283289 : Nat.Prime 283289 := by
  norm_num

theorem p514051 : Nat.Prime 514051 := by
  norm_num

theorem p678061 : Nat.Prime 678061 := by
  norm_num

theorem p1164199 : Nat.Prime 1164199 := by
  apply from_list (3 : ZMod 1164199) [2,3,7,53,523] {2,3,7,53,523} (by decide +kernel) (by decide +kernel)
  · change (3 : ZMod 1164199)^1164198=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (3 : ZMod 1164199)^582099≠1
      rw [show (3 : ZMod 1164199)^582099=1164198 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p3,?_⟩
      change (3 : ZMod 1164199)^388066≠1
      rw [show (3 : ZMod 1164199)^388066=496974 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p7,?_⟩
      change (3 : ZMod 1164199)^166314≠1
      rw [show (3 : ZMod 1164199)^166314=1006224 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p53,?_⟩
      change (3 : ZMod 1164199)^21966≠1
      rw [show (3 : ZMod 1164199)^21966=788333 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p523,?_⟩
      change (3 : ZMod 1164199)^2226≠1
      rw [show (3 : ZMod 1164199)^2226=1071247 by reduce_mod_char]
      decide +kernel

theorem p1410077 : Nat.Prime 1410077 := by
  apply from_list (2 : ZMod 1410077) [2,2,61,5779] {2,61,5779} (by decide +kernel) (by decide +kernel)
  · change (2 : ZMod 1410077)^1410076=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (2 : ZMod 1410077)^705038≠1
      rw [show (2 : ZMod 1410077)^705038=1410076 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p61,?_⟩
      change (2 : ZMod 1410077)^23116≠1
      rw [show (2 : ZMod 1410077)^23116=286297 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p5779,?_⟩
      change (2 : ZMod 1410077)^244≠1
      rw [show (2 : ZMod 1410077)^244=645404 by reduce_mod_char]
      decide +kernel

theorem p12793609 : Nat.Prime 12793609 := by
  apply from_list (7 : ZMod 12793609) [2,2,2,3,3,137,1297] {2,3,137,1297} (by decide +kernel) (by decide +kernel)
  · change (7 : ZMod 12793609)^12793608=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (7 : ZMod 12793609)^6396804≠1
      rw [show (7 : ZMod 12793609)^6396804=12793608 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p3,?_⟩
      change (7 : ZMod 12793609)^4264536≠1
      rw [show (7 : ZMod 12793609)^4264536=7239201 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p137,?_⟩
      change (7 : ZMod 12793609)^93384≠1
      rw [show (7 : ZMod 12793609)^93384=8164738 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p1297,?_⟩
      change (7 : ZMod 12793609)^9864≠1
      rw [show (7 : ZMod 12793609)^9864=3777765 by reduce_mod_char]
      decide +kernel

theorem p44019793 : Nat.Prime 44019793 := by
  apply from_list (7 : ZMod 44019793) [2,2,2,2,3,3,23,13291] {2,3,23,13291} (by decide +kernel) (by decide +kernel)
  · change (7 : ZMod 44019793)^44019792=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (7 : ZMod 44019793)^22009896≠1
      rw [show (7 : ZMod 44019793)^22009896=44019792 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p3,?_⟩
      change (7 : ZMod 44019793)^14673264≠1
      rw [show (7 : ZMod 44019793)^14673264=20996761 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p23,?_⟩
      change (7 : ZMod 44019793)^1913904≠1
      rw [show (7 : ZMod 44019793)^1913904=11535799 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p13291,?_⟩
      change (7 : ZMod 44019793)^3312≠1
      rw [show (7 : ZMod 44019793)^3312=10817806 by reduce_mod_char]
      decide +kernel

theorem p276375091 : Nat.Prime 276375091 := by
  apply from_list (2 : ZMod 276375091) [2,3,5,139,191,347] {2,3,5,139,191,347} (by decide +kernel) (by decide +kernel)
  · change (2 : ZMod 276375091)^276375090=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (2 : ZMod 276375091)^138187545≠1
      rw [show (2 : ZMod 276375091)^138187545=276375090 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p3,?_⟩
      change (2 : ZMod 276375091)^92125030≠1
      rw [show (2 : ZMod 276375091)^92125030=83702584 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p5,?_⟩
      change (2 : ZMod 276375091)^55275018≠1
      rw [show (2 : ZMod 276375091)^55275018=239908016 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p139,?_⟩
      change (2 : ZMod 276375091)^1988310≠1
      rw [show (2 : ZMod 276375091)^1988310=3810688 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p191,?_⟩
      change (2 : ZMod 276375091)^1446990≠1
      rw [show (2 : ZMod 276375091)^1446990=71002186 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p347,?_⟩
      change (2 : ZMod 276375091)^796470≠1
      rw [show (2 : ZMod 276375091)^796470=270525280 by reduce_mod_char]
      decide +kernel

theorem p293256277 : Nat.Prime 293256277 := by
  apply from_list (5 : ZMod 293256277) [2,2,3,3079,7937] {2,3,3079,7937} (by decide +kernel) (by decide +kernel)
  · change (5 : ZMod 293256277)^293256276=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (5 : ZMod 293256277)^146628138≠1
      rw [show (5 : ZMod 293256277)^146628138=293256276 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p3,?_⟩
      change (5 : ZMod 293256277)^97752092≠1
      rw [show (5 : ZMod 293256277)^97752092=157107600 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p3079,?_⟩
      change (5 : ZMod 293256277)^95244≠1
      rw [show (5 : ZMod 293256277)^95244=101283016 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p7937,?_⟩
      change (5 : ZMod 293256277)^36948≠1
      rw [show (5 : ZMod 293256277)^36948=194997544 by reduce_mod_char]
      decide +kernel

theorem p542558909 : Nat.Prime 542558909 := by
  apply from_list (3 : ZMod 542558909) [2,2,19,107,137,487] {2,19,107,137,487} (by decide +kernel) (by decide +kernel)
  · change (3 : ZMod 542558909)^542558908=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (3 : ZMod 542558909)^271279454≠1
      rw [show (3 : ZMod 542558909)^271279454=542558908 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p19,?_⟩
      change (3 : ZMod 542558909)^28555732≠1
      rw [show (3 : ZMod 542558909)^28555732=203882705 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p107,?_⟩
      change (3 : ZMod 542558909)^5070644≠1
      rw [show (3 : ZMod 542558909)^5070644=33674975 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p137,?_⟩
      change (3 : ZMod 542558909)^3960284≠1
      rw [show (3 : ZMod 542558909)^3960284=274319835 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p487,?_⟩
      change (3 : ZMod 542558909)^1114084≠1
      rw [show (3 : ZMod 542558909)^1114084=442517344 by reduce_mod_char]
      decide +kernel

theorem p24827163253 : Nat.Prime 24827163253 := by
  apply from_list (6 : ZMod 24827163253) [2,2,3,47,44019793] {2,3,47,44019793} (by decide +kernel) (by decide +kernel)
  · change (6 : ZMod 24827163253)^24827163252=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (6 : ZMod 24827163253)^12413581626≠1
      rw [show (6 : ZMod 24827163253)^12413581626=24827163252 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p3,?_⟩
      change (6 : ZMod 24827163253)^8275721084≠1
      rw [show (6 : ZMod 24827163253)^8275721084=16776710484 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p47,?_⟩
      change (6 : ZMod 24827163253)^528237516≠1
      rw [show (6 : ZMod 24827163253)^528237516=13230842087 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p44019793,?_⟩
      change (6 : ZMod 24827163253)^564≠1
      rw [show (6 : ZMod 24827163253)^564=20981972232 by reduce_mod_char]
      decide +kernel

theorem p40469366227 : Nat.Prime 40469366227 := by
  apply from_list (2 : ZMod 40469366227) [2,3,23,293256277] {2,3,23,293256277} (by decide +kernel) (by decide +kernel)
  · change (2 : ZMod 40469366227)^40469366226=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (2 : ZMod 40469366227)^20234683113≠1
      rw [show (2 : ZMod 40469366227)^20234683113=40469366226 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p3,?_⟩
      change (2 : ZMod 40469366227)^13489788742≠1
      rw [show (2 : ZMod 40469366227)^13489788742=25943015038 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p23,?_⟩
      change (2 : ZMod 40469366227)^1759537662≠1
      rw [show (2 : ZMod 40469366227)^1759537662=23000543578 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p293256277,?_⟩
      change (2 : ZMod 40469366227)^138≠1
      rw [show (2 : ZMod 40469366227)^138=29636205237 by reduce_mod_char]
      decide +kernel

theorem p70525124609 : Nat.Prime 70525124609 := by
  apply from_list (3 : ZMod 70525124609) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,33629] {2,33629} (by decide +kernel) (by decide +kernel)
  · change (3 : ZMod 70525124609)^70525124608=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h
    · subst p; refine ⟨p2,?_⟩
      change (3 : ZMod 70525124609)^35262562304≠1
      rw [show (3 : ZMod 70525124609)^35262562304=70525124608 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p33629,?_⟩
      change (3 : ZMod 70525124609)^2097152≠1
      rw [show (3 : ZMod 70525124609)^2097152=41758406289 by reduce_mod_char]
      decide +kernel

theorem p161682554881 : Nat.Prime 161682554881 := by
  apply from_list (31 : ZMod 161682554881) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,7,11,89] {2,3,5,7,11,89} (by decide +kernel) (by decide +kernel)
  · change (31 : ZMod 161682554881)^161682554880=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (31 : ZMod 161682554881)^80841277440≠1
      rw [show (31 : ZMod 161682554881)^80841277440=161682554880 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p3,?_⟩
      change (31 : ZMod 161682554881)^53894184960≠1
      rw [show (31 : ZMod 161682554881)^53894184960=51317120649 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p5,?_⟩
      change (31 : ZMod 161682554881)^32336510976≠1
      rw [show (31 : ZMod 161682554881)^32336510976=90856096301 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p7,?_⟩
      change (31 : ZMod 161682554881)^23097507840≠1
      rw [show (31 : ZMod 161682554881)^23097507840=5645139987 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p11,?_⟩
      change (31 : ZMod 161682554881)^14698414080≠1
      rw [show (31 : ZMod 161682554881)^14698414080=87496196605 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p89,?_⟩
      change (31 : ZMod 161682554881)^1816657920≠1
      rw [show (31 : ZMod 161682554881)^1816657920=114833206851 by reduce_mod_char]
      decide +kernel

theorem p323365109761 : Nat.Prime 323365109761 := by
  apply from_list (23 : ZMod 323365109761) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,7,11,89] {2,3,5,7,11,89} (by decide +kernel) (by decide +kernel)
  · change (23 : ZMod 323365109761)^323365109760=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (23 : ZMod 323365109761)^161682554880≠1
      rw [show (23 : ZMod 323365109761)^161682554880=323365109760 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p3,?_⟩
      change (23 : ZMod 323365109761)^107788369920≠1
      rw [show (23 : ZMod 323365109761)^107788369920=243824470911 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p5,?_⟩
      change (23 : ZMod 323365109761)^64673021952≠1
      rw [show (23 : ZMod 323365109761)^64673021952=223403792769 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p7,?_⟩
      change (23 : ZMod 323365109761)^46195015680≠1
      rw [show (23 : ZMod 323365109761)^46195015680=302201451784 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p11,?_⟩
      change (23 : ZMod 323365109761)^29396828160≠1
      rw [show (23 : ZMod 323365109761)^29396828160=276363038569 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p89,?_⟩
      change (23 : ZMod 323365109761)^3633315840≠1
      rw [show (23 : ZMod 323365109761)^3633315840=166025110832 by reduce_mod_char]
      decide +kernel

theorem p646730219521 : Nat.Prime 646730219521 := by
  apply from_list (93 : ZMod 646730219521) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,7,11,89] {2,3,5,7,11,89} (by decide +kernel) (by decide +kernel)
  · change (93 : ZMod 646730219521)^646730219520=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (93 : ZMod 646730219521)^323365109760≠1
      rw [show (93 : ZMod 646730219521)^323365109760=646730219520 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p3,?_⟩
      change (93 : ZMod 646730219521)^215576739840≠1
      rw [show (93 : ZMod 646730219521)^215576739840=238470838201 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p5,?_⟩
      change (93 : ZMod 646730219521)^129346043904≠1
      rw [show (93 : ZMod 646730219521)^129346043904=221372628197 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p7,?_⟩
      change (93 : ZMod 646730219521)^92390031360≠1
      rw [show (93 : ZMod 646730219521)^92390031360=254375314516 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p11,?_⟩
      change (93 : ZMod 646730219521)^58793656320≠1
      rw [show (93 : ZMod 646730219521)^58793656320=211618615694 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p89,?_⟩
      change (93 : ZMod 646730219521)^7266631680≠1
      rw [show (93 : ZMod 646730219521)^7266631680=178119698545 by reduce_mod_char]
      decide +kernel

theorem p4908421616159 : Nat.Prime 4908421616159 := by
  apply from_list (19 : ZMod 4908421616159) [2,191831,12793609] {2,191831,12793609} (by decide +kernel) (by decide +kernel)
  · change (19 : ZMod 4908421616159)^4908421616158=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (19 : ZMod 4908421616159)^2454210808079≠1
      rw [show (19 : ZMod 4908421616159)^2454210808079=4908421616158 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p191831,?_⟩
      change (19 : ZMod 4908421616159)^25587218≠1
      rw [show (19 : ZMod 4908421616159)^25587218=4401720435336 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p12793609,?_⟩
      change (19 : ZMod 4908421616159)^383662≠1
      rw [show (19 : ZMod 4908421616159)^383662=3978043523778 by reduce_mod_char]
      decide +kernel

theorem p15641112849391 : Nat.Prime 15641112849391 := by
  apply from_list (3 : ZMod 15641112849391) [2,3,3,5,7,24827163253] {2,3,5,7,24827163253} (by decide +kernel) (by decide +kernel)
  · change (3 : ZMod 15641112849391)^15641112849390=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (3 : ZMod 15641112849391)^7820556424695≠1
      rw [show (3 : ZMod 15641112849391)^7820556424695=15641112849390 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p3,?_⟩
      change (3 : ZMod 15641112849391)^5213704283130≠1
      rw [show (3 : ZMod 15641112849391)^5213704283130=4472313362237 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p5,?_⟩
      change (3 : ZMod 15641112849391)^3128222569878≠1
      rw [show (3 : ZMod 15641112849391)^3128222569878=3251069273389 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p7,?_⟩
      change (3 : ZMod 15641112849391)^2234444692770≠1
      rw [show (3 : ZMod 15641112849391)^2234444692770=5111015190537 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p24827163253,?_⟩
      change (3 : ZMod 15641112849391)^630≠1
      rw [show (3 : ZMod 15641112849391)^630=10477202741200 by reduce_mod_char]
      decide +kernel

theorem p69290733008201 : Nat.Prime 69290733008201 := by
  apply from_list (6 : ZMod 69290733008201) [2,2,2,5,5,11,73,1523,283289] {2,5,11,73,1523,283289} (by decide +kernel) (by decide +kernel)
  · change (6 : ZMod 69290733008201)^69290733008200=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (6 : ZMod 69290733008201)^34645366504100≠1
      rw [show (6 : ZMod 69290733008201)^34645366504100=69290733008200 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p5,?_⟩
      change (6 : ZMod 69290733008201)^13858146601640≠1
      rw [show (6 : ZMod 69290733008201)^13858146601640=45469476998767 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p11,?_⟩
      change (6 : ZMod 69290733008201)^6299157546200≠1
      rw [show (6 : ZMod 69290733008201)^6299157546200=42176290925752 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p73,?_⟩
      change (6 : ZMod 69290733008201)^949188123400≠1
      rw [show (6 : ZMod 69290733008201)^949188123400=68720124339916 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p1523,?_⟩
      change (6 : ZMod 69290733008201)^45496213400≠1
      rw [show (6 : ZMod 69290733008201)^45496213400=8677003214567 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p283289,?_⟩
      change (6 : ZMod 69290733008201)^244593800≠1
      rw [show (6 : ZMod 69290733008201)^244593800=56112614061734 by reduce_mod_char]
      decide +kernel

theorem p293170206289944751 : Nat.Prime 293170206289944751 := by
  apply from_list (6 : ZMod 293170206289944751) [2,3,5,5,5,13,743,40469366227] {2,3,5,13,743,40469366227} (by decide +kernel) (by decide +kernel)
  · change (6 : ZMod 293170206289944751)^293170206289944750=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (6 : ZMod 293170206289944751)^146585103144972375≠1
      rw [show (6 : ZMod 293170206289944751)^146585103144972375=293170206289944750 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p3,?_⟩
      change (6 : ZMod 293170206289944751)^97723402096648250≠1
      rw [show (6 : ZMod 293170206289944751)^97723402096648250=92408223720083656 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p5,?_⟩
      change (6 : ZMod 293170206289944751)^58634041257988950≠1
      rw [show (6 : ZMod 293170206289944751)^58634041257988950=63565254397563495 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p13,?_⟩
      change (6 : ZMod 293170206289944751)^22551554329995750≠1
      rw [show (6 : ZMod 293170206289944751)^22551554329995750=123651329416282964 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p743,?_⟩
      change (6 : ZMod 293170206289944751)^394576320713250≠1
      rw [show (6 : ZMod 293170206289944751)^394576320713250=102059834855408616 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p40469366227,?_⟩
      change (6 : ZMod 293170206289944751)^7244250≠1
      rw [show (6 : ZMod 293170206289944751)^7244250=204859248845798460 by reduce_mod_char]
      decide +kernel

theorem p157502714408345958676231 : Nat.Prime 157502714408345958676231 := by
  apply from_list (3 : ZMod 157502714408345958676231) [2,3,5,1933,173647,15641112849391] {2,3,5,1933,173647,15641112849391} (by decide +kernel) (by decide +kernel)
  · change (3 : ZMod 157502714408345958676231)^157502714408345958676230=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (3 : ZMod 157502714408345958676231)^78751357204172979338115≠1
      rw [show (3 : ZMod 157502714408345958676231)^78751357204172979338115=157502714408345958676230 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p3,?_⟩
      change (3 : ZMod 157502714408345958676231)^52500904802781986225410≠1
      rw [show (3 : ZMod 157502714408345958676231)^52500904802781986225410=104067647003248232985988 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p5,?_⟩
      change (3 : ZMod 157502714408345958676231)^31500542881669191735246≠1
      rw [show (3 : ZMod 157502714408345958676231)^31500542881669191735246=120182173552960596928186 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p1933,?_⟩
      change (3 : ZMod 157502714408345958676231)^81480969688745969310≠1
      rw [show (3 : ZMod 157502714408345958676231)^81480969688745969310=146271921913683969547617 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p173647,?_⟩
      change (3 : ZMod 157502714408345958676231)^907028134136184090≠1
      rw [show (3 : ZMod 157502714408345958676231)^907028134136184090=36134109882471112310188 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p15641112849391,?_⟩
      change (3 : ZMod 157502714408345958676231)^10069789530≠1
      rw [show (3 : ZMod 157502714408345958676231)^10069789530=4737211760275940369233 by reduce_mod_char]
      decide +kernel

theorem p2726371986408468544685558611 : Nat.Prime 2726371986408468544685558611 := by
  apply from_list (2 : ZMod 2726371986408468544685558611) [2,3,5,577,157502714408345958676231] {2,3,5,577,157502714408345958676231} (by decide +kernel) (by decide +kernel)
  · change (2 : ZMod 2726371986408468544685558611)^2726371986408468544685558610=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (2 : ZMod 2726371986408468544685558611)^1363185993204234272342779305≠1
      rw [show (2 : ZMod 2726371986408468544685558611)^1363185993204234272342779305=2726371986408468544685558610 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p3,?_⟩
      change (2 : ZMod 2726371986408468544685558611)^908790662136156181561852870≠1
      rw [show (2 : ZMod 2726371986408468544685558611)^908790662136156181561852870=109755578434992334413780083 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p5,?_⟩
      change (2 : ZMod 2726371986408468544685558611)^545274397281693708937111722≠1
      rw [show (2 : ZMod 2726371986408468544685558611)^545274397281693708937111722=254891844555394918209698655 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p577,?_⟩
      change (2 : ZMod 2726371986408468544685558611)^4725081432250378760286930≠1
      rw [show (2 : ZMod 2726371986408468544685558611)^4725081432250378760286930=378554198390725838854063423 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p157502714408345958676231,?_⟩
      change (2 : ZMod 2726371986408468544685558611)^17310≠1
      rw [show (2 : ZMod 2726371986408468544685558611)^17310=1346492749426639678288338897 by reduce_mod_char]
      decide +kernel

theorem p8962167624028624126082526703 : Nat.Prime 8962167624028624126082526703 := by
  apply from_list (3 : ZMod 8962167624028624126082526703) [2,3,67,389,1609,514051,69290733008201] {2,3,67,389,1609,514051,69290733008201} (by decide +kernel) (by decide +kernel)
  · change (3 : ZMod 8962167624028624126082526703)^8962167624028624126082526702=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (3 : ZMod 8962167624028624126082526703)^4481083812014312063041263351≠1
      rw [show (3 : ZMod 8962167624028624126082526703)^4481083812014312063041263351=8962167624028624126082526702 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p3,?_⟩
      change (3 : ZMod 8962167624028624126082526703)^2987389208009541375360842234≠1
      rw [show (3 : ZMod 8962167624028624126082526703)^2987389208009541375360842234=6209150061032907827142894700 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p67,?_⟩
      change (3 : ZMod 8962167624028624126082526703)^133763695881024240687798906≠1
      rw [show (3 : ZMod 8962167624028624126082526703)^133763695881024240687798906=8687610136831885948698525051 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p389,?_⟩
      change (3 : ZMod 8962167624028624126082526703)^23038991321410344797127318≠1
      rw [show (3 : ZMod 8962167624028624126082526703)^23038991321410344797127318=2642048798186005210673921050 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p1609,?_⟩
      change (3 : ZMod 8962167624028624126082526703)^5570023383485782551946878≠1
      rw [show (3 : ZMod 8962167624028624126082526703)^5570023383485782551946878=8263359030881216799743754801 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p514051,?_⟩
      change (3 : ZMod 8962167624028624126082526703)^17434393910387537668602≠1
      rw [show (3 : ZMod 8962167624028624126082526703)^17434393910387537668602=563603371222538768260361955 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p69290733008201,?_⟩
      change (3 : ZMod 8962167624028624126082526703)^129341504050302≠1
      rw [show (3 : ZMod 8962167624028624126082526703)^129341504050302=8082304244742597620303006564 by reduce_mod_char]
      decide +kernel

theorem p37590055514133754286524446080499713 : Nat.Prime 37590055514133754286524446080499713 := by
  apply from_list (3 : ZMod 37590055514133754286524446080499713) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,8962167624028624126082526703] {2,8962167624028624126082526703} (by decide +kernel) (by decide +kernel)
  · change (3 : ZMod 37590055514133754286524446080499713)^37590055514133754286524446080499712=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h
    · subst p; refine ⟨p2,?_⟩
      change (3 : ZMod 37590055514133754286524446080499713)^18795027757066877143262223040249856≠1
      rw [show (3 : ZMod 37590055514133754286524446080499713)^18795027757066877143262223040249856=37590055514133754286524446080499712 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p8962167624028624126082526703,?_⟩
      change (3 : ZMod 37590055514133754286524446080499713)^4194304≠1
      rw [show (3 : ZMod 37590055514133754286524446080499713)^4194304=25340475974606741312139255153083069 by reduce_mod_char]
      decide +kernel

#print axioms p37590055514133754286524446080499713
end FermatLucasTree
