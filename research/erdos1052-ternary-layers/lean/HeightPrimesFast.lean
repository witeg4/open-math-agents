import LucasChecks
import DyadicPrime

namespace TernaryHeightPrimes
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
theorem prime2 : Nat.Prime 2 := by
  decide +kernel
theorem prime3 : Nat.Prime 3 := by
  decide +kernel
theorem prime5 : Nat.Prime 5 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=1) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime7 : Nat.Prime 7 := by
  decide +kernel
theorem prime11 : Nat.Prime 11 := by
  decide +kernel
theorem prime13 : Nat.Prime 13 := by
  decide +kernel
theorem prime17 : Nat.Prime 17 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=3) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime19 : Nat.Prime 19 := by
  decide +kernel
theorem prime23 : Nat.Prime 23 := by
  decide +kernel
theorem prime29 : Nat.Prime 29 := by
  decide +kernel
theorem prime31 : Nat.Prime 31 := by
  decide +kernel
theorem prime37 : Nat.Prime 37 := by
  decide +kernel
theorem prime41 : Nat.Prime 41 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=2) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime43 : Nat.Prime 43 := by
  decide +kernel
theorem prime47 : Nat.Prime 47 := by
  decide +kernel
theorem prime53 : Nat.Prime 53 := by
  decide +kernel
theorem prime59 : Nat.Prime 59 := by
  decide +kernel
theorem prime61 : Nat.Prime 61 := by
  decide +kernel
theorem prime67 : Nat.Prime 67 := by
  decide +kernel
theorem prime71 : Nat.Prime 71 := by
  decide +kernel
theorem prime73 : Nat.Prime 73 := by
  decide +kernel
theorem prime79 : Nat.Prime 79 := by
  decide +kernel
theorem prime97 : Nat.Prime 97 := by
  decide +kernel
theorem prime101 : Nat.Prime 101 := by
  decide +kernel
theorem prime103 : Nat.Prime 103 := by
  decide +kernel
theorem prime127 : Nat.Prime 127 := by
  decide +kernel
theorem prime131 : Nat.Prime 131 := by
  decide +kernel
theorem prime137 : Nat.Prime 137 := by
  decide +kernel
theorem prime151 : Nat.Prime 151 := by
  decide +kernel
theorem prime157 : Nat.Prime 157 := by
  decide +kernel
theorem prime193 : Nat.Prime 193 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=3) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime227 : Nat.Prime 227 := by
  decide +kernel
theorem prime257 : Nat.Prime 257 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=7) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime263 : Nat.Prime 263 := by
  apply TernaryLucas.check (a:=5) (by decide) [(2,1),(131,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> first | exact prime2 | exact prime131
  · decide +kernel
  · decide +kernel
theorem prime281 : Nat.Prime 281 := by
  apply TernaryLucas.check (a:=3) (by decide) [(2,3),(5,1),(7,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime5 | exact prime7
  · decide +kernel
  · decide +kernel
theorem prime307 : Nat.Prime 307 := by
  apply TernaryLucas.check (a:=5) (by decide) [(2,1),(3,2),(17,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime17
  · decide +kernel
  · decide +kernel
theorem prime313 : Nat.Prime 313 := by
  apply TernaryLucas.check (a:=10) (by decide) [(2,3),(3,1),(13,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime13
  · decide +kernel
  · decide +kernel
theorem prime379 : Nat.Prime 379 := by
  apply TernaryLucas.check (a:=2) (by decide) [(2,1),(3,3),(7,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime7
  · decide +kernel
  · decide +kernel
theorem prime409 : Nat.Prime 409 := by
  apply TernaryLucas.check (a:=21) (by decide) [(2,3),(3,1),(17,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime17
  · decide +kernel
  · decide +kernel
theorem prime439 : Nat.Prime 439 := by
  apply TernaryLucas.check (a:=15) (by decide) [(2,1),(3,1),(73,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime73
  · decide +kernel
  · decide +kernel
theorem prime463 : Nat.Prime 463 := by
  apply TernaryLucas.check (a:=3) (by decide) [(2,1),(3,1),(7,1),(11,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime7 | exact prime11
  · decide +kernel
  · decide +kernel
theorem prime509 : Nat.Prime 509 := by
  apply TernaryLucas.check (a:=2) (by decide) [(2,2),(127,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> first | exact prime2 | exact prime127
  · decide +kernel
  · decide +kernel
theorem prime521 : Nat.Prime 521 := by
  apply TernaryLucas.check (a:=3) (by decide) [(2,3),(5,1),(13,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime5 | exact prime13
  · decide +kernel
  · decide +kernel
theorem prime547 : Nat.Prime 547 := by
  apply TernaryLucas.check (a:=2) (by decide) [(2,1),(3,1),(7,1),(13,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime7 | exact prime13
  · decide +kernel
  · decide +kernel
theorem prime569 : Nat.Prime 569 := by
  apply TernaryLucas.check (a:=3) (by decide) [(2,3),(71,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> first | exact prime2 | exact prime71
  · decide +kernel
  · decide +kernel
theorem prime601 : Nat.Prime 601 := by
  apply TernaryLucas.check (a:=7) (by decide) [(2,3),(3,1),(5,2)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime5
  · decide +kernel
  · decide +kernel
theorem prime619 : Nat.Prime 619 := by
  apply TernaryLucas.check (a:=2) (by decide) [(2,1),(3,1),(103,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime103
  · decide +kernel
  · decide +kernel
theorem prime809 : Nat.Prime 809 := by
  apply TernaryLucas.check (a:=3) (by decide) [(2,3),(101,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> first | exact prime2 | exact prime101
  · decide +kernel
  · decide +kernel
theorem prime1013 : Nat.Prime 1013 := by
  apply TernaryLucas.check (a:=3) (by decide) [(2,2),(11,1),(23,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime11 | exact prime23
  · decide +kernel
  · decide +kernel
theorem prime1021 : Nat.Prime 1021 := by
  apply TernaryLucas.check (a:=10) (by decide) [(2,2),(3,1),(5,1),(17,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime5 | exact prime17
  · decide +kernel
  · decide +kernel
theorem prime1117 : Nat.Prime 1117 := by
  apply TernaryLucas.check (a:=2) (by decide) [(2,2),(3,2),(31,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime31
  · decide +kernel
  · decide +kernel
theorem prime1151 : Nat.Prime 1151 := by
  apply TernaryLucas.check (a:=17) (by decide) [(2,1),(5,2),(23,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime5 | exact prime23
  · decide +kernel
  · decide +kernel
theorem prime1229 : Nat.Prime 1229 := by
  apply TernaryLucas.check (a:=2) (by decide) [(2,2),(307,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> first | exact prime2 | exact prime307
  · decide +kernel
  · decide +kernel
theorem prime1259 : Nat.Prime 1259 := by
  apply TernaryLucas.check (a:=2) (by decide) [(2,1),(17,1),(37,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime17 | exact prime37
  · decide +kernel
  · decide +kernel
theorem prime1693 : Nat.Prime 1693 := by
  apply TernaryLucas.check (a:=2) (by decide) [(2,2),(3,2),(47,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime47
  · decide +kernel
  · decide +kernel
theorem prime2027 : Nat.Prime 2027 := by
  apply TernaryLucas.check (a:=2) (by decide) [(2,1),(1013,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> first | exact prime2 | exact prime1013
  · decide +kernel
  · decide +kernel
theorem prime2381 : Nat.Prime 2381 := by
  apply TernaryLucas.check (a:=3) (by decide) [(2,2),(5,1),(7,1),(17,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> first | exact prime2 | exact prime5 | exact prime7 | exact prime17
  · decide +kernel
  · decide +kernel
theorem prime3361 : Nat.Prime 3361 := by
  apply TernaryLucas.check (a:=22) (by decide) [(2,5),(3,1),(5,1),(7,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime5 | exact prime7
  · decide +kernel
  · decide +kernel
theorem prime3499 : Nat.Prime 3499 := by
  apply TernaryLucas.check (a:=2) (by decide) [(2,1),(3,1),(11,1),(53,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime11 | exact prime53
  · decide +kernel
  · decide +kernel
theorem prime4721 : Nat.Prime 4721 := by
  apply TernaryLucas.check (a:=6) (by decide) [(2,4),(5,1),(59,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime5 | exact prime59
  · decide +kernel
  · decide +kernel
theorem prime6907 : Nat.Prime 6907 := by
  apply TernaryLucas.check (a:=2) (by decide) [(2,1),(3,1),(1151,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime1151
  · decide +kernel
  · decide +kernel
theorem prime7369 : Nat.Prime 7369 := by
  apply TernaryLucas.check (a:=7) (by decide) [(2,3),(3,1),(307,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime307
  · decide +kernel
  · decide +kernel
theorem prime12289 : Nat.Prime 12289 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=8) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime15289 : Nat.Prime 15289 := by
  apply TernaryLucas.check (a:=11) (by decide) [(2,3),(3,1),(7,2),(13,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime7 | exact prime13
  · decide +kernel
  · decide +kernel
theorem prime16829 : Nat.Prime 16829 := by
  apply TernaryLucas.check (a:=2) (by decide) [(2,2),(7,1),(601,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime7 | exact prime601
  · decide +kernel
  · decide +kernel
theorem prime29633 : Nat.Prime 29633 := by
  apply TernaryLucas.check (a:=3) (by decide) [(2,6),(463,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> first | exact prime2 | exact prime463
  · decide +kernel
  · decide +kernel
theorem prime59393 : Nat.Prime 59393 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=10) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime65537 : Nat.Prime 65537 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=15) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime103837 : Nat.Prime 103837 := by
  apply TernaryLucas.check (a:=5) (by decide) [(2,2),(3,1),(17,1),(509,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime17 | exact prime509
  · decide +kernel
  · decide +kernel
theorem prime128189 : Nat.Prime 128189 := by
  apply TernaryLucas.check (a:=2) (by decide) [(2,2),(73,1),(439,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime73 | exact prime439
  · decide +kernel
  · decide +kernel
theorem prime162119 : Nat.Prime 162119 := by
  apply TernaryLucas.check (a:=11) (by decide) [(2,1),(11,1),(7369,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime11 | exact prime7369
  · decide +kernel
  · decide +kernel
theorem prime250361 : Nat.Prime 250361 := by
  apply TernaryLucas.check (a:=6) (by decide) [(2,3),(5,1),(11,1),(569,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> first | exact prime2 | exact prime5 | exact prime11 | exact prime569
  · decide +kernel
  · decide +kernel
theorem prime275201 : Nat.Prime 275201 := by
  apply TernaryLucas.check (a:=6) (by decide) [(2,8),(5,2),(43,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime5 | exact prime43
  · decide +kernel
  · decide +kernel
theorem prime324239 : Nat.Prime 324239 := by
  apply TernaryLucas.check (a:=11) (by decide) [(2,1),(162119,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> first | exact prime2 | exact prime162119
  · decide +kernel
  · decide +kernel
theorem prime500723 : Nat.Prime 500723 := by
  apply TernaryLucas.check (a:=2) (by decide) [(2,1),(250361,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> first | exact prime2 | exact prime250361
  · decide +kernel
  · decide +kernel
theorem prime786433 : Nat.Prime 786433 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=15) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime790529 : Nat.Prime 790529 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=11) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime1025513 : Nat.Prime 1025513 := by
  apply TernaryLucas.check (a:=3) (by decide) [(2,3),(128189,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> first | exact prime2 | exact prime128189
  · decide +kernel
  · decide +kernel
theorem prime1132639 : Nat.Prime 1132639 := by
  apply TernaryLucas.check (a:=3) (by decide) [(2,1),(3,1),(13,2),(1117,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime13 | exact prime1117
  · decide +kernel
  · decide +kernel
theorem prime2157187 : Nat.Prime 2157187 := by
  apply TernaryLucas.check (a:=2) (by decide) [(2,1),(3,1),(151,1),(2381,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime151 | exact prime2381
  · decide +kernel
  · decide +kernel
theorem prime13631489 : Nat.Prime 13631489 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=19) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime20387503 : Nat.Prime 20387503 := by
  apply TernaryLucas.check (a:=3) (by decide) [(2,1),(3,2),(1132639,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime1132639
  · decide +kernel
  · decide +kernel
theorem prime21523361 : Nat.Prime 21523361 := by
  apply TernaryLucas.check (a:=6) (by decide) [(2,5),(5,1),(17,1),(41,1),(193,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> first | exact prime2 | exact prime5 | exact prime17 | exact prime41 | exact prime193
  · decide +kernel
  · decide +kernel
theorem prime25049627 : Nat.Prime 25049627 := by
  apply TernaryLucas.check (a:=2) (by decide) [(2,1),(7,1),(379,1),(4721,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> first | exact prime2 | exact prime7 | exact prime379 | exact prime4721
  · decide +kernel
  · decide +kernel
theorem prime134382593 : Nat.Prime 134382593 := by
  apply TernaryLucas.check (a:=5) (by decide) [(2,10),(19,1),(6907,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime19 | exact prime6907
  · decide +kernel
  · decide +kernel
theorem prime155189249 : Nat.Prime 155189249 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=21) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime280434311 : Nat.Prime 280434311 := by
  apply TernaryLucas.check (a:=19) (by decide) [(2,1),(5,1),(13,1),(2157187,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> first | exact prime2 | exact prime5 | exact prime13 | exact prime2157187
  · decide +kernel
  · decide +kernel
theorem prime2243474489 : Nat.Prime 2243474489 := by
  apply TernaryLucas.check (a:=3) (by decide) [(2,3),(280434311,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> first | exact prime2 | exact prime280434311
  · decide +kernel
  · decide +kernel
theorem prime3221225473 : Nat.Prime 3221225473 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=26) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime22434744889 : Nat.Prime 22434744889 := by
  apply TernaryLucas.check (a:=11) (by decide) [(2,3),(3,2),(31,2),(324239,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> first | exact prime2 | exact prime3 | exact prime31 | exact prime324239
  · decide +kernel
  · decide +kernel
theorem prime77309411329 : Nat.Prime 77309411329 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=29) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime206158430209 : Nat.Prime 206158430209 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=32) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime4638564679681 : Nat.Prime 4638564679681 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=31) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime46179488366593 : Nat.Prime 46179488366593 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=39) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime50474455662593 : Nat.Prime 50474455662593 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=34) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime273963078909953 : Nat.Prime 273963078909953 := by
  apply TernaryLucas.check (a:=5) (by decide) [(2,32),(227,1),(281,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> first | exact prime2 | exact prime227 | exact prime281
  · decide +kernel
  · decide +kernel
theorem prime911220261519361 : Nat.Prime 911220261519361 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=36) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime926510094425921 : Nat.Prime 926510094425921 := by
  apply TernaryLucas.check (a:=7) (by decide) [(2,6),(5,1),(17,1),(41,1),(193,1),(21523361,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime2 | exact prime5 | exact prime17 | exact prime41 | exact prime193 | exact prime21523361
  · decide +kernel
  · decide +kernel
theorem prime7881299347898369 : Nat.Prime 7881299347898369 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=49) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime891712726219358209 : Nat.Prime 891712726219358209 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=51) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime354523362666605445121 : Nat.Prime 354523362666605445121 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=56) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime7593565304454389503623169 : Nat.Prime 7593565304454389503623169 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=72) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime21760664753063325144711169 : Nat.Prime 21760664753063325144711169 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=79) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime1716841910146256242328924544641 : Nat.Prime 1716841910146256242328924544641 := by
  apply TernaryLucas.check (a:=6) (by decide) [(2,7),(5,1),(17,1),(41,1),(193,1),(21523361,1),(926510094425921,1)]
  · decide +kernel
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime2 | exact prime5 | exact prime17 | exact prime41 | exact prime193 | exact prime21523361 | exact prime926510094425921
  · decide +kernel
  · decide +kernel
theorem prime3466626613007060596533128813211138654209 : Nat.Prime 3466626613007060596533128813211138654209 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=123) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime52614058943912505055332653977786188707613571547137 : Nat.Prime 52614058943912505055332653977786188707613571547137 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=158) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime876900982398541750922210899629769811793559525785601 : Nat.Prime 876900982398541750922210899629769811793559525785601 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=161) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime1065982756728227315964812624862438927461545798533121 : Nat.Prime 1065982756728227315964812624862438927461545798533121 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=155) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime3781052718625742465308256651589845623870815539313824570380237270766206320641 : Nat.Prime 3781052718625742465308256651589845623870815539313824570380237270766206320641 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=241) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime14951909251446370576765151943186864802218931656496569389629291254755538080464483850160734608556033 : Nat.Prime 14951909251446370576765151943186864802218931656496569389629291254755538080464483850160734608556033 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=319) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime1983167906370745796855745924098313119485214048892843657853946385823217373708934037475567631319145854542773636075070074912769 : Nat.Prime 1983167906370745796855745924098313119485214048892843657853946385823217373708934037475567631319145854542773636075070074912769 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=403) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
theorem prime2129410325084785812156222093421888284239183673888627129730928317912029164394720478494700343887979195978796450018357943164652153208833 : Nat.Prime 2129410325084785812156222093421888284239183673888627129730928317912029164394720478494700343887979195978796450018357943164652153208833 := by
  apply TernaryPrimitiveLayer.prime_of_dyadic_hit (k:=435) (by decide) (by decide) _ (by decide +kernel)
  exact TernaryPrimitiveLayer.dyadic_hit_of_check (by decide +kernel)
end TernaryHeightPrimes
