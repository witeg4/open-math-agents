import HeightPrimesFast
import PathSound

namespace TernaryHeightCertificates
set_option maxRecDepth 200000
open TernaryPrimePath TernaryHeightPrimes TernaryPrimitiveLayer

theorem height3 {n : ℕ} (m : Model (2^3) n) : False := by
  have h193 : Reach (2^3) 193 := Reach.seed prime193 (by decide) (dyadic_hit_of_check (q:=193) (k:=3) (by decide +kernel))
  have h97 : Reach (2^3) 97 := Reach.child h193 prime97 (by decide) (by decide +kernel)
  exact reject_square (q:=7) (r:=97) m prime7 (by decide) (Source.shift h97 (by decide +kernel))

theorem height4 {n : ℕ} (m : Model (2^4) n) : False := by
  have h21523361 : Reach (2^4) 21523361 := Reach.seed prime21523361 (by decide) (dyadic_hit_of_check (q:=21523361) (k:=4) (by decide +kernel))
  have h61 : Reach (2^4) 61 := Reach.child h21523361 prime61 (by decide) (by decide +kernel)
  exact reject_collision (q:=31) (r:=21523361) (s:=61) m prime31 (by decide) (by decide) (Source.shift h21523361 (by decide +kernel)) (Source.shift h61 (by decide +kernel))

theorem height5 {n : ℕ} (m : Model (2^5) n) : False := by
  have h926510094425921 : Reach (2^5) 926510094425921 := Reach.seed prime926510094425921 (by decide) (dyadic_hit_of_check (q:=926510094425921) (k:=5) (by decide +kernel))
  have h22434744889 : Reach (2^5) 22434744889 := Reach.child h926510094425921 prime22434744889 (by decide) (by decide +kernel)
  have h2243474489 : Reach (2^5) 2243474489 := Reach.child h22434744889 prime2243474489 (by decide) (by decide +kernel)
  exact reject_collision (q:=5) (r:=22434744889) (s:=2243474489) m prime5 (by decide) (by decide) (Source.shift h22434744889 (by decide +kernel)) (Source.shift h2243474489 (by decide +kernel))

theorem height6 {n : ℕ} (m : Model (2^6) n) : False := by
  have h1716841910146256242328924544641 : Reach (2^6) 1716841910146256242328924544641 := Reach.seed prime1716841910146256242328924544641 (by decide) (dyadic_hit_of_check (q:=1716841910146256242328924544641) (k:=6) (by decide +kernel))
  exact reject_square (q:=7) (r:=1716841910146256242328924544641) m prime7 (by decide) (Source.shift h1716841910146256242328924544641 (by decide +kernel))

theorem height7 {n : ℕ} (m : Model (2^7) n) : False := by
  have h257 : Reach (2^7) 257 := Reach.seed prime257 (by decide) (dyadic_hit_of_check (q:=257) (k:=7) (by decide +kernel))
  have h43 : Reach (2^7) 43 := Reach.child h257 prime43 (by decide) (by decide +kernel)
  have h275201 : Reach (2^7) 275201 := Reach.seed prime275201 (by decide) (dyadic_hit_of_check (q:=275201) (k:=7) (by decide +kernel))
  have h15289 : Reach (2^7) 15289 := Reach.child h275201 prime15289 (by decide) (by decide +kernel)
  exact reject_collision (q:=11) (r:=43) (s:=15289) m prime11 (by decide) (by decide) (Source.shift h43 (by decide +kernel)) (Source.shift h15289 (by decide +kernel))

theorem height8 {n : ℕ} (m : Model (2^8) n) : False := by
  have h12289 : Reach (2^8) 12289 := Reach.seed prime12289 (by decide) (dyadic_hit_of_check (q:=12289) (k:=8) (by decide +kernel))
  have h1229 : Reach (2^8) 1229 := Reach.child h12289 prime1229 (by decide) (by decide +kernel)
  exact reject_collision (q:=5) (r:=12289) (s:=1229) m prime5 (by decide) (by decide) (Source.shift h12289 (by decide +kernel)) (Source.shift h1229 (by decide +kernel))

theorem height9 {n : ℕ} (m : Model (2^9) n) : False := by
  have h134382593 : Reach (2^9) 134382593 := Reach.seed prime134382593 (by decide) (dyadic_hit_of_check (q:=134382593) (k:=9) (by decide +kernel))
  have h3499 : Reach (2^9) 3499 := Reach.child h134382593 prime3499 (by decide) (by decide +kernel)
  exact reject_square (q:=5) (r:=3499) m prime5 (by decide) (Source.shift h3499 (by decide +kernel))

theorem height10 {n : ℕ} (m : Model (2^10) n) : False := by
  have h59393 : Reach (2^10) 59393 := Reach.seed prime59393 (by decide) (dyadic_hit_of_check (q:=59393) (k:=10) (by decide +kernel))
  have h19 : Reach (2^10) 19 := Reach.child h59393 prime19 (by decide) (by decide +kernel)
  have h521 : Reach (2^10) 521 := Reach.child h59393 prime521 (by decide) (by decide +kernel)
  have h29 : Reach (2^10) 29 := Reach.child h521 prime29 (by decide) (by decide +kernel)
  exact reject_collision (q:=5) (r:=19) (s:=29) m prime5 (by decide) (by decide) (Source.shift h19 (by decide +kernel)) (Source.shift h29 (by decide +kernel))

theorem height11 {n : ℕ} (m : Model (2^11) n) : False := by
  have h790529 : Reach (2^11) 790529 := Reach.seed prime790529 (by decide) (dyadic_hit_of_check (q:=790529) (k:=11) (by decide +kernel))
  have h2027 : Reach (2^11) 2027 := Reach.child h790529 prime2027 (by decide) (by decide +kernel)
  exact reject_square (q:=13) (r:=2027) m prime13 (by decide) (Source.shift h2027 (by decide +kernel))

theorem height15 {n : ℕ} (m : Model (2^15) n) : False := by
  have h65537 : Reach (2^15) 65537 := Reach.seed prime65537 (by decide) (dyadic_hit_of_check (q:=65537) (k:=15) (by decide +kernel))
  have h786433 : Reach (2^15) 786433 := Reach.seed prime786433 (by decide) (dyadic_hit_of_check (q:=786433) (k:=15) (by decide +kernel))
  exact reject_collision (q:=11) (r:=65537) (s:=786433) m prime11 (by decide) (by decide) (Source.shift h65537 (by decide +kernel)) (Source.shift h786433 (by decide +kernel))

theorem height19 {n : ℕ} (m : Model (2^19) n) : False := by
  have h13631489 : Reach (2^19) 13631489 := Reach.seed prime13631489 (by decide) (dyadic_hit_of_check (q:=13631489) (k:=19) (by decide +kernel))
  have h16829 : Reach (2^19) 16829 := Reach.child h13631489 prime16829 (by decide) (by decide +kernel)
  exact reject_collision (q:=5) (r:=13631489) (s:=16829) m prime5 (by decide) (by decide) (Source.shift h13631489 (by decide +kernel)) (Source.shift h16829 (by decide +kernel))

theorem height21 {n : ℕ} (m : Model (2^21) n) : False := by
  have h155189249 : Reach (2^21) 155189249 := Reach.seed prime155189249 (by decide) (dyadic_hit_of_check (q:=155189249) (k:=21) (by decide +kernel))
  exact reject_square (q:=5) (r:=155189249) m prime5 (by decide) (Source.shift h155189249 (by decide +kernel))

theorem height26 {n : ℕ} (m : Model (2^26) n) : False := by
  have h3221225473 : Reach (2^26) 3221225473 := Reach.seed prime3221225473 (by decide) (dyadic_hit_of_check (q:=3221225473) (k:=26) (by decide +kernel))
  have h20387503 : Reach (2^26) 20387503 := Reach.child h3221225473 prime20387503 (by decide) (by decide +kernel)
  have h43 : Reach (2^26) 43 := Reach.child h20387503 prime43 (by decide) (by decide +kernel)
  have h29633 : Reach (2^26) 29633 := Reach.child h20387503 prime29633 (by decide) (by decide +kernel)
  exact reject_collision (q:=11) (r:=43) (s:=29633) m prime11 (by decide) (by decide) (Source.shift h43 (by decide +kernel)) (Source.shift h29633 (by decide +kernel))

theorem height29 {n : ℕ} (m : Model (2^29) n) : False := by
  have h77309411329 : Reach (2^29) 77309411329 := Reach.seed prime77309411329 (by decide) (dyadic_hit_of_check (q:=77309411329) (k:=29) (by decide +kernel))
  have h29 : Reach (2^29) 29 := Reach.child h77309411329 prime29 (by decide) (by decide +kernel)
  exact reject_collision (q:=5) (r:=77309411329) (s:=29) m prime5 (by decide) (by decide) (Source.shift h77309411329 (by decide +kernel)) (Source.shift h29 (by decide +kernel))

theorem height31 {n : ℕ} (m : Model (2^31) n) : False := by
  have h273963078909953 : Reach (2^31) 273963078909953 := Reach.seed prime273963078909953 (by decide) (dyadic_hit_of_check (q:=273963078909953) (k:=31) (by decide +kernel))
  have h4638564679681 : Reach (2^31) 4638564679681 := Reach.seed prime4638564679681 (by decide) (dyadic_hit_of_check (q:=4638564679681) (k:=31) (by decide +kernel))
  have h500723 : Reach (2^31) 500723 := Reach.child h4638564679681 prime500723 (by decide) (by decide +kernel)
  exact reject_collision (q:=7) (r:=273963078909953) (s:=500723) m prime7 (by decide) (by decide) (Source.shift h273963078909953 (by decide +kernel)) (Source.shift h500723 (by decide +kernel))

theorem height32 {n : ℕ} (m : Model (2^32) n) : False := by
  have h206158430209 : Reach (2^32) 206158430209 := Reach.seed prime206158430209 (by decide) (dyadic_hit_of_check (q:=206158430209) (k:=32) (by decide +kernel))
  have h25049627 : Reach (2^32) 25049627 := Reach.child h206158430209 prime25049627 (by decide) (by decide +kernel)
  have h1693 : Reach (2^32) 1693 := Reach.child h25049627 prime1693 (by decide) (by decide +kernel)
  exact reject_square (q:=11) (r:=1693) m prime11 (by decide) (Source.shift h1693 (by decide +kernel))

theorem height34 {n : ℕ} (m : Model (2^34) n) : False := by
  have h50474455662593 : Reach (2^34) 50474455662593 := Reach.seed prime50474455662593 (by decide) (dyadic_hit_of_check (q:=50474455662593) (k:=34) (by decide +kernel))
  have h103837 : Reach (2^34) 103837 := Reach.child h50474455662593 prime103837 (by decide) (by decide +kernel)
  have h1025513 : Reach (2^34) 1025513 := Reach.child h50474455662593 prime1025513 (by decide) (by decide +kernel)
  exact reject_collision (q:=7) (r:=103837) (s:=1025513) m prime7 (by decide) (by decide) (Source.shift h103837 (by decide +kernel)) (Source.shift h1025513 (by decide +kernel))

theorem height36 {n : ℕ} (m : Model (2^36) n) : False := by
  have h911220261519361 : Reach (2^36) 911220261519361 := Reach.seed prime911220261519361 (by decide) (dyadic_hit_of_check (q:=911220261519361) (k:=36) (by decide +kernel))
  have h1021 : Reach (2^36) 1021 := Reach.child h911220261519361 prime1021 (by decide) (by decide +kernel)
  have h73 : Reach (2^36) 73 := Reach.child h1021 prime73 (by decide) (by decide +kernel)
  have h37 : Reach (2^36) 37 := Reach.child h73 prime37 (by decide) (by decide +kernel)
  exact reject_collision (q:=19) (r:=911220261519361) (s:=37) m prime19 (by decide) (by decide) (Source.shift h911220261519361 (by decide +kernel)) (Source.shift h37 (by decide +kernel))

theorem height39 {n : ℕ} (m : Model (2^39) n) : False := by
  have h46179488366593 : Reach (2^39) 46179488366593 := Reach.seed prime46179488366593 (by decide) (dyadic_hit_of_check (q:=46179488366593) (k:=39) (by decide +kernel))
  have h263 : Reach (2^39) 263 := Reach.child h46179488366593 prime263 (by decide) (by decide +kernel)
  exact reject_collision (q:=11) (r:=46179488366593) (s:=263) m prime11 (by decide) (by decide) (Source.shift h46179488366593 (by decide +kernel)) (Source.shift h263 (by decide +kernel))

theorem height49 {n : ℕ} (m : Model (2^49) n) : False := by
  have h7881299347898369 : Reach (2^49) 7881299347898369 := Reach.seed prime7881299347898369 (by decide) (dyadic_hit_of_check (q:=7881299347898369) (k:=49) (by decide +kernel))
  have h619 : Reach (2^49) 619 := Reach.child h7881299347898369 prime619 (by decide) (by decide +kernel)
  exact reject_collision (q:=5) (r:=7881299347898369) (s:=619) m prime5 (by decide) (by decide) (Source.shift h7881299347898369 (by decide +kernel)) (Source.shift h619 (by decide +kernel))

theorem height51 {n : ℕ} (m : Model (2^51) n) : False := by
  have h891712726219358209 : Reach (2^51) 891712726219358209 := Reach.seed prime891712726219358209 (by decide) (dyadic_hit_of_check (q:=891712726219358209) (k:=51) (by decide +kernel))
  have h313 : Reach (2^51) 313 := Reach.child h891712726219358209 prime313 (by decide) (by decide +kernel)
  have h157 : Reach (2^51) 157 := Reach.child h313 prime157 (by decide) (by decide +kernel)
  have h79 : Reach (2^51) 79 := Reach.child h157 prime79 (by decide) (by decide +kernel)
  exact reject_collision (q:=5) (r:=891712726219358209) (s:=79) m prime5 (by decide) (by decide) (Source.shift h891712726219358209 (by decide +kernel)) (Source.shift h79 (by decide +kernel))

theorem height56 {n : ℕ} (m : Model (2^56) n) : False := by
  have h354523362666605445121 : Reach (2^56) 354523362666605445121 := Reach.seed prime354523362666605445121 (by decide) (dyadic_hit_of_check (q:=354523362666605445121) (k:=56) (by decide +kernel))
  have h193 : Reach (2^56) 193 := Reach.child h354523362666605445121 prime193 (by decide) (by decide +kernel)
  have h97 : Reach (2^56) 97 := Reach.child h193 prime97 (by decide) (by decide +kernel)
  exact reject_square (q:=7) (r:=97) m prime7 (by decide) (Source.shift h97 (by decide +kernel))

theorem height72 {n : ℕ} (m : Model (2^72) n) : False := by
  have h7593565304454389503623169 : Reach (2^72) 7593565304454389503623169 := Reach.seed prime7593565304454389503623169 (by decide) (dyadic_hit_of_check (q:=7593565304454389503623169) (k:=72) (by decide +kernel))
  exact reject_square (q:=7) (r:=7593565304454389503623169) m prime7 (by decide) (Source.shift h7593565304454389503623169 (by decide +kernel))

theorem height79 {n : ℕ} (m : Model (2^79) n) : False := by
  have h21760664753063325144711169 : Reach (2^79) 21760664753063325144711169 := Reach.seed prime21760664753063325144711169 (by decide) (dyadic_hit_of_check (q:=21760664753063325144711169) (k:=79) (by decide +kernel))
  have h409 : Reach (2^79) 409 := Reach.child h21760664753063325144711169 prime409 (by decide) (by decide +kernel)
  exact reject_collision (q:=5) (r:=21760664753063325144711169) (s:=409) m prime5 (by decide) (by decide) (Source.shift h21760664753063325144711169 (by decide +kernel)) (Source.shift h409 (by decide +kernel))

theorem height123 {n : ℕ} (m : Model (2^123) n) : False := by
  have h3466626613007060596533128813211138654209 : Reach (2^123) 3466626613007060596533128813211138654209 := Reach.seed prime3466626613007060596533128813211138654209 (by decide) (dyadic_hit_of_check (q:=3466626613007060596533128813211138654209) (k:=123) (by decide +kernel))
  have h19 : Reach (2^123) 19 := Reach.child h3466626613007060596533128813211138654209 prime19 (by decide) (by decide +kernel)
  exact reject_collision (q:=5) (r:=3466626613007060596533128813211138654209) (s:=19) m prime5 (by decide) (by decide) (Source.shift h3466626613007060596533128813211138654209 (by decide +kernel)) (Source.shift h19 (by decide +kernel))

theorem height155 {n : ℕ} (m : Model (2^155) n) : False := by
  have h1065982756728227315964812624862438927461545798533121 : Reach (2^155) 1065982756728227315964812624862438927461545798533121 := Reach.seed prime1065982756728227315964812624862438927461545798533121 (by decide) (dyadic_hit_of_check (q:=1065982756728227315964812624862438927461545798533121) (k:=155) (by decide +kernel))
  have h547 : Reach (2^155) 547 := Reach.child h1065982756728227315964812624862438927461545798533121 prime547 (by decide) (by decide +kernel)
  exact reject_collision (q:=137) (r:=1065982756728227315964812624862438927461545798533121) (s:=547) m prime137 (by decide) (by decide) (Source.shift h1065982756728227315964812624862438927461545798533121 (by decide +kernel)) (Source.shift h547 (by decide +kernel))

theorem height158 {n : ℕ} (m : Model (2^158) n) : False := by
  have h52614058943912505055332653977786188707613571547137 : Reach (2^158) 52614058943912505055332653977786188707613571547137 := Reach.seed prime52614058943912505055332653977786188707613571547137 (by decide) (dyadic_hit_of_check (q:=52614058943912505055332653977786188707613571547137) (k:=158) (by decide +kernel))
  have h59 : Reach (2^158) 59 := Reach.child h52614058943912505055332653977786188707613571547137 prime59 (by decide) (by decide +kernel)
  have h809 : Reach (2^158) 809 := Reach.child h52614058943912505055332653977786188707613571547137 prime809 (by decide) (by decide +kernel)
  exact reject_collision (q:=5) (r:=59) (s:=809) m prime5 (by decide) (by decide) (Source.shift h59 (by decide +kernel)) (Source.shift h809 (by decide +kernel))

theorem height161 {n : ℕ} (m : Model (2^161) n) : False := by
  have h876900982398541750922210899629769811793559525785601 : Reach (2^161) 876900982398541750922210899629769811793559525785601 := Reach.seed prime876900982398541750922210899629769811793559525785601 (by decide) (dyadic_hit_of_check (q:=876900982398541750922210899629769811793559525785601) (k:=161) (by decide +kernel))
  exact reject_square (q:=67) (r:=876900982398541750922210899629769811793559525785601) m prime67 (by decide) (Source.shift h876900982398541750922210899629769811793559525785601 (by decide +kernel))

theorem height241 {n : ℕ} (m : Model (2^241) n) : False := by
  have h3781052718625742465308256651589845623870815539313824570380237270766206320641 : Reach (2^241) 3781052718625742465308256651589845623870815539313824570380237270766206320641 := Reach.seed prime3781052718625742465308256651589845623870815539313824570380237270766206320641 (by decide) (dyadic_hit_of_check (q:=3781052718625742465308256651589845623870815539313824570380237270766206320641) (k:=241) (by decide +kernel))
  have h1259 : Reach (2^241) 1259 := Reach.child h3781052718625742465308256651589845623870815539313824570380237270766206320641 prime1259 (by decide) (by decide +kernel)
  exact reject_collision (q:=7) (r:=3781052718625742465308256651589845623870815539313824570380237270766206320641) (s:=1259) m prime7 (by decide) (by decide) (Source.shift h3781052718625742465308256651589845623870815539313824570380237270766206320641 (by decide +kernel)) (Source.shift h1259 (by decide +kernel))

theorem height319 {n : ℕ} (m : Model (2^319) n) : False := by
  have h14951909251446370576765151943186864802218931656496569389629291254755538080464483850160734608556033 : Reach (2^319) 14951909251446370576765151943186864802218931656496569389629291254755538080464483850160734608556033 := Reach.seed prime14951909251446370576765151943186864802218931656496569389629291254755538080464483850160734608556033 (by decide) (dyadic_hit_of_check (q:=14951909251446370576765151943186864802218931656496569389629291254755538080464483850160734608556033) (k:=319) (by decide +kernel))
  have h3361 : Reach (2^319) 3361 := Reach.child h14951909251446370576765151943186864802218931656496569389629291254755538080464483850160734608556033 prime3361 (by decide) (by decide +kernel)
  exact reject_square (q:=41) (r:=3361) m prime41 (by decide) (Source.shift h3361 (by decide +kernel))

theorem height403 {n : ℕ} (m : Model (2^403) n) : False := by
  have h1983167906370745796855745924098313119485214048892843657853946385823217373708934037475567631319145854542773636075070074912769 : Reach (2^403) 1983167906370745796855745924098313119485214048892843657853946385823217373708934037475567631319145854542773636075070074912769 := Reach.seed prime1983167906370745796855745924098313119485214048892843657853946385823217373708934037475567631319145854542773636075070074912769 (by decide) (dyadic_hit_of_check (q:=1983167906370745796855745924098313119485214048892843657853946385823217373708934037475567631319145854542773636075070074912769) (k:=403) (by decide +kernel))
  exact reject_square (q:=11) (r:=1983167906370745796855745924098313119485214048892843657853946385823217373708934037475567631319145854542773636075070074912769) m prime11 (by decide) (Source.shift h1983167906370745796855745924098313119485214048892843657853946385823217373708934037475567631319145854542773636075070074912769 (by decide +kernel))

theorem height435 {n : ℕ} (m : Model (2^435) n) : False := by
  have h2129410325084785812156222093421888284239183673888627129730928317912029164394720478494700343887979195978796450018357943164652153208833 : Reach (2^435) 2129410325084785812156222093421888284239183673888627129730928317912029164394720478494700343887979195978796450018357943164652153208833 := Reach.seed prime2129410325084785812156222093421888284239183673888627129730928317912029164394720478494700343887979195978796450018357943164652153208833 (by decide) (dyadic_hit_of_check (q:=2129410325084785812156222093421888284239183673888627129730928317912029164394720478494700343887979195978796450018357943164652153208833) (k:=435) (by decide +kernel))
  have h97 : Reach (2^435) 97 := Reach.child h2129410325084785812156222093421888284239183673888627129730928317912029164394720478494700343887979195978796450018357943164652153208833 prime97 (by decide) (by decide +kernel)
  exact reject_square (q:=7) (r:=97) m prime7 (by decide) (Source.shift h97 (by decide +kernel))

theorem exclusions {k n : ℕ} (m : Model (2^k) n)
    (h : k∈([3,4,5,6,7,8,9,10,11,15,19,21,26,29,31,32,34,36,39,49,51,56,72,79,123,155,158,161,241,319,403,435] : List ℕ)) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact height3 m
  · exact height4 m
  · exact height5 m
  · exact height6 m
  · exact height7 m
  · exact height8 m
  · exact height9 m
  · exact height10 m
  · exact height11 m
  · exact height15 m
  · exact height19 m
  · exact height21 m
  · exact height26 m
  · exact height29 m
  · exact height31 m
  · exact height32 m
  · exact height34 m
  · exact height36 m
  · exact height39 m
  · exact height49 m
  · exact height51 m
  · exact height56 m
  · exact height72 m
  · exact height79 m
  · exact height123 m
  · exact height155 m
  · exact height158 m
  · exact height161 m
  · exact height241 m
  · exact height319 m
  · exact height403 m
  · exact height435 m

#print axioms exclusions
end TernaryHeightCertificates
