import FermatLucasTree
namespace FermatPackedPrimes
open FermatLucasTree
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

theorem p151 : Nat.Prime 151 := by
  norm_num

theorem p239 : Nat.Prime 239 := by
  norm_num

theorem p349 : Nat.Prime 349 := by
  norm_num

theorem p397 : Nat.Prime 397 := by
  norm_num

theorem p1483 : Nat.Prime 1483 := by
  norm_num

theorem p3823 : Nat.Prime 3823 := by
  norm_num

theorem p5737 : Nat.Prime 5737 := by
  norm_num

theorem p26177 : Nat.Prime 26177 := by
  norm_num

theorem p43801 : Nat.Prime 43801 := by
  norm_num

theorem p114689 : Nat.Prime 114689 := by
  norm_num

theorem p211153 : Nat.Prime 211153 := by
  norm_num

theorem p354259 : Nat.Prime 354259 := by
  norm_num

theorem p369023 : Nat.Prime 369023 := by
  norm_num

theorem p708517 : Nat.Prime 708517 := by
  norm_num

theorem p929807 : Nat.Prime 929807 := by
  norm_num

theorem p18596141 : Nat.Prime 18596141 := by
  apply from_list (2 : ZMod 18596141) [2,2,5,929807] {2,5,929807} (by decide +kernel) (by decide +kernel)
  · change (2 : ZMod 18596141)^18596140=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (2 : ZMod 18596141)^9298070≠1
      rw [show (2 : ZMod 18596141)^9298070=18596140 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p5,?_⟩
      change (2 : ZMod 18596141)^3719228≠1
      rw [show (2 : ZMod 18596141)^3719228=6691667 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p929807,?_⟩
      change (2 : ZMod 18596141)^20≠1
      rw [show (2 : ZMod 18596141)^20=1048576 by reduce_mod_char]
      decide +kernel

theorem p26017793 : Nat.Prime 26017793 := by
  apply from_list (3 : ZMod 26017793) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,397] {2,397} (by decide +kernel) (by decide +kernel)
  · change (3 : ZMod 26017793)^26017792=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h
    · subst p; refine ⟨p2,?_⟩
      change (3 : ZMod 26017793)^13008896≠1
      rw [show (3 : ZMod 26017793)^13008896=26017792 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p397,?_⟩
      change (3 : ZMod 26017793)^65536≠1
      rw [show (3 : ZMod 26017793)^65536=6782830 by reduce_mod_char]
      decide +kernel

theorem p29521841 : Nat.Prime 29521841 := by
  apply from_list (3 : ZMod 29521841) [2,2,2,2,5,369023] {2,5,369023} (by decide +kernel) (by decide +kernel)
  · change (3 : ZMod 29521841)^29521840=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (3 : ZMod 29521841)^14760920≠1
      rw [show (3 : ZMod 29521841)^14760920=29521840 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p5,?_⟩
      change (3 : ZMod 29521841)^5904368≠1
      rw [show (3 : ZMod 29521841)^5904368=28715234 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p369023,?_⟩
      change (3 : ZMod 29521841)^80≠1
      rw [show (3 : ZMod 29521841)^80=959861 by reduce_mod_char]
      decide +kernel

theorem p63766529 : Nat.Prime 63766529 := by
  apply from_list (13 : ZMod 63766529) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,7,139] {2,7,139} (by decide +kernel) (by decide +kernel)
  · change (13 : ZMod 63766529)^63766528=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (13 : ZMod 63766529)^31883264≠1
      rw [show (13 : ZMod 63766529)^31883264=63766528 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p7,?_⟩
      change (13 : ZMod 63766529)^9109504≠1
      rw [show (13 : ZMod 63766529)^9109504=59264981 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p139,?_⟩
      change (13 : ZMod 63766529)^458752≠1
      rw [show (13 : ZMod 63766529)^458752=36823255 by reduce_mod_char]
      decide +kernel

theorem p77483921 : Nat.Prime 77483921 := by
  apply from_list (3 : ZMod 77483921) [2,2,2,2,5,37,26177] {2,5,37,26177} (by decide +kernel) (by decide +kernel)
  · change (3 : ZMod 77483921)^77483920=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (3 : ZMod 77483921)^38741960≠1
      rw [show (3 : ZMod 77483921)^38741960=77483920 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p5,?_⟩
      change (3 : ZMod 77483921)^15496784≠1
      rw [show (3 : ZMod 77483921)^15496784=52947719 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p37,?_⟩
      change (3 : ZMod 77483921)^2094160≠1
      rw [show (3 : ZMod 77483921)^2094160=23127840 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p26177,?_⟩
      change (3 : ZMod 77483921)^2960≠1
      rw [show (3 : ZMod 77483921)^2960=50594530 by reduce_mod_char]
      decide +kernel

theorem p929807051 : Nat.Prime 929807051 := by
  apply from_list (2 : ZMod 929807051) [2,5,5,18596141] {2,5,18596141} (by decide +kernel) (by decide +kernel)
  · change (2 : ZMod 929807051)^929807050=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (2 : ZMod 929807051)^464903525≠1
      rw [show (2 : ZMod 929807051)^464903525=929807050 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p5,?_⟩
      change (2 : ZMod 929807051)^185961410≠1
      rw [show (2 : ZMod 929807051)^185961410=749076422 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p18596141,?_⟩
      change (2 : ZMod 929807051)^50≠1
      rw [show (2 : ZMod 929807051)^50=268014928 by reduce_mod_char]
      decide +kernel

theorem p1859614103 : Nat.Prime 1859614103 := by
  apply from_list (5 : ZMod 1859614103) [2,929807051] {2,929807051} (by decide +kernel) (by decide +kernel)
  · change (5 : ZMod 1859614103)^1859614102=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h
    · subst p; refine ⟨p2,?_⟩
      change (5 : ZMod 1859614103)^929807051≠1
      rw [show (5 : ZMod 1859614103)^929807051=1859614102 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p929807051,?_⟩
      change (5 : ZMod 1859614103)^2≠1
      rw [show (5 : ZMod 1859614103)^2=25 by reduce_mod_char]
      decide +kernel

theorem p7438456411 : Nat.Prime 7438456411 := by
  apply from_list (2 : ZMod 7438456411) [2,3,5,7,11,47,131,523] {2,3,5,7,11,47,131,523} (by decide +kernel) (by decide +kernel)
  · change (2 : ZMod 7438456411)^7438456410=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h|h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (2 : ZMod 7438456411)^3719228205≠1
      rw [show (2 : ZMod 7438456411)^3719228205=7438456410 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p3,?_⟩
      change (2 : ZMod 7438456411)^2479485470≠1
      rw [show (2 : ZMod 7438456411)^2479485470=6833936687 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p5,?_⟩
      change (2 : ZMod 7438456411)^1487691282≠1
      rw [show (2 : ZMod 7438456411)^1487691282=1547304633 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p7,?_⟩
      change (2 : ZMod 7438456411)^1062636630≠1
      rw [show (2 : ZMod 7438456411)^1062636630=1906754733 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p11,?_⟩
      change (2 : ZMod 7438456411)^676223310≠1
      rw [show (2 : ZMod 7438456411)^676223310=6940934780 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p47,?_⟩
      change (2 : ZMod 7438456411)^158265030≠1
      rw [show (2 : ZMod 7438456411)^158265030=5475575019 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p131,?_⟩
      change (2 : ZMod 7438456411)^56782110≠1
      rw [show (2 : ZMod 7438456411)^56782110=6795200521 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p523,?_⟩
      change (2 : ZMod 7438456411)^14222670≠1
      rw [show (2 : ZMod 7438456411)^14222670=6517657845 by reduce_mod_char]
      decide +kernel

theorem p10570788409 : Nat.Prime 10570788409 := by
  apply from_list (21 : ZMod 10570788409) [2,2,2,3,23,37,349,1483] {2,3,23,37,349,1483} (by decide +kernel) (by decide +kernel)
  · change (21 : ZMod 10570788409)^10570788408=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (21 : ZMod 10570788409)^5285394204≠1
      rw [show (21 : ZMod 10570788409)^5285394204=10570788408 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p3,?_⟩
      change (21 : ZMod 10570788409)^3523596136≠1
      rw [show (21 : ZMod 10570788409)^3523596136=5793380199 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p23,?_⟩
      change (21 : ZMod 10570788409)^459599496≠1
      rw [show (21 : ZMod 10570788409)^459599496=8260013562 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p37,?_⟩
      change (21 : ZMod 10570788409)^285696984≠1
      rw [show (21 : ZMod 10570788409)^285696984=6616107619 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p349,?_⟩
      change (21 : ZMod 10570788409)^30288792≠1
      rw [show (21 : ZMod 10570788409)^30288792=303123304 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p1483,?_⟩
      change (21 : ZMod 10570788409)^7127976≠1
      rw [show (21 : ZMod 10570788409)^7127976=7377694812 by reduce_mod_char]
      decide +kernel

theorem p190274191361 : Nat.Prime 190274191361 := by
  apply from_list (3 : ZMod 190274191361) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,11,211153] {2,5,11,211153} (by decide +kernel) (by decide +kernel)
  · change (3 : ZMod 190274191361)^190274191360=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (3 : ZMod 190274191361)^95137095680≠1
      rw [show (3 : ZMod 190274191361)^95137095680=190274191360 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p5,?_⟩
      change (3 : ZMod 190274191361)^38054838272≠1
      rw [show (3 : ZMod 190274191361)^38054838272=143396534158 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p11,?_⟩
      change (3 : ZMod 190274191361)^17297653760≠1
      rw [show (3 : ZMod 190274191361)^17297653760=75995081630 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p211153,?_⟩
      change (3 : ZMod 190274191361)^901120≠1
      rw [show (3 : ZMod 190274191361)^901120=21662065745 by reduce_mod_char]
      decide +kernel

theorem p1256132134125569 : Nat.Prime 1256132134125569 := by
  apply from_list (3 : ZMod 1256132134125569) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,7,7,53,29521841] {2,7,53,29521841} (by decide +kernel) (by decide +kernel)
  · change (3 : ZMod 1256132134125569)^1256132134125568=1
    reduce_mod_char
  · intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with h|h|h|h
    · subst p; refine ⟨p2,?_⟩
      change (3 : ZMod 1256132134125569)^628066067062784≠1
      rw [show (3 : ZMod 1256132134125569)^628066067062784=1256132134125568 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p7,?_⟩
      change (3 : ZMod 1256132134125569)^179447447732224≠1
      rw [show (3 : ZMod 1256132134125569)^179447447732224=570934364061052 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p53,?_⟩
      change (3 : ZMod 1256132134125569)^23700606304256≠1
      rw [show (3 : ZMod 1256132134125569)^23700606304256=159358420649732 by reduce_mod_char]
      decide +kernel
    · subst p; refine ⟨p29521841,?_⟩
      change (3 : ZMod 1256132134125569)^42549248≠1
      rw [show (3 : ZMod 1256132134125569)^42549248=537359989796777 by reduce_mod_char]
      decide +kernel

#print axioms p1256132134125569
end FermatPackedPrimes
