import CoreChains

/-! Independently checked obstructions for 130 odd-multiple exponent classes
of pure powers of three, and disjunctions for mixed cores. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace CoreExponentTable
open Finset
abbrev Row := ℕ × ℕ × List ℕ
def valid (r : Row) := CoreChains.check r.1 r.2.1 r.2.2



private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_13 : Nat.Prime 13 := by norm_num

private theorem prime_17 : Nat.Prime 17 := by norm_num

private theorem prime_19 : Nat.Prime 19 := by norm_num

private theorem prime_23 : Nat.Prime 23 := by norm_num

private theorem prime_29 : Nat.Prime 29 := by norm_num

private theorem prime_31 : Nat.Prime 31 := by norm_num

private theorem prime_37 : Nat.Prime 37 := by norm_num

private theorem prime_41 : Nat.Prime 41 := by norm_num

private theorem prime_59 : Nat.Prime 59 := by norm_num

private theorem prime_61 : Nat.Prime 61 := by norm_num

private theorem prime_67 : Nat.Prime 67 := by norm_num

private theorem prime_73 : Nat.Prime 73 := by norm_num

private theorem prime_79 : Nat.Prime 79 := by norm_num

private theorem prime_83 : Nat.Prime 83 := by norm_num

private theorem prime_89 : Nat.Prime 89 := by norm_num

private theorem prime_97 : Nat.Prime 97 := by norm_num

private theorem prime_103 : Nat.Prime 103 := by norm_num

private theorem prime_109 : Nat.Prime 109 := by norm_num

private theorem prime_113 : Nat.Prime 113 := by norm_num

private theorem prime_137 : Nat.Prime 137 := by norm_num

private theorem prime_139 : Nat.Prime 139 := by norm_num

private theorem prime_149 : Nat.Prime 149 := by norm_num

private theorem prime_151 : Nat.Prime 151 := by norm_num

private theorem prime_157 : Nat.Prime 157 := by norm_num

private theorem prime_173 : Nat.Prime 173 := by norm_num

private theorem prime_179 : Nat.Prime 179 := by norm_num

private theorem prime_181 : Nat.Prime 181 := by norm_num

private theorem prime_193 : Nat.Prime 193 := by norm_num

private theorem prime_197 : Nat.Prime 197 := by norm_num

private theorem prime_199 : Nat.Prime 199 := by norm_num

private theorem prime_227 : Nat.Prime 227 := by norm_num

private theorem prime_233 : Nat.Prime 233 := by norm_num

private theorem prime_239 : Nat.Prime 239 := by norm_num

private theorem prime_269 : Nat.Prime 269 := by norm_num

private theorem prime_271 : Nat.Prime 271 := by norm_num

private theorem prime_293 : Nat.Prime 293 := by norm_num

private theorem prime_307 : Nat.Prime 307 := by norm_num

private theorem prime_331 : Nat.Prime 331 := by norm_num

private theorem prime_349 : Nat.Prime 349 := by norm_num

private theorem prime_353 : Nat.Prime 353 := by norm_num

private theorem prime_367 : Nat.Prime 367 := by norm_num

private theorem prime_389 : Nat.Prime 389 := by norm_num

private theorem prime_433 : Nat.Prime 433 := by norm_num

private theorem prime_439 : Nat.Prime 439 := by norm_num

private theorem prime_449 : Nat.Prime 449 := by norm_num

private theorem prime_467 : Nat.Prime 467 := by norm_num

private theorem prime_499 : Nat.Prime 499 := by norm_num

private theorem prime_509 : Nat.Prime 509 := by norm_num

private theorem prime_547 : Nat.Prime 547 := by norm_num

private theorem prime_569 : Nat.Prime 569 := by norm_num

private theorem prime_619 : Nat.Prime 619 := by norm_num

private theorem prime_653 : Nat.Prime 653 := by norm_num

private theorem prime_661 : Nat.Prime 661 := by norm_num

private theorem prime_677 : Nat.Prime 677 := by norm_num

private theorem prime_701 : Nat.Prime 701 := by norm_num

private theorem prime_727 : Nat.Prime 727 := by norm_num

private theorem prime_797 : Nat.Prime 797 := by norm_num

private theorem prime_809 : Nat.Prime 809 := by norm_num

private theorem prime_823 : Nat.Prime 823 := by norm_num

private theorem prime_839 : Nat.Prime 839 := by norm_num

private theorem prime_857 : Nat.Prime 857 := by norm_num

private theorem prime_877 : Nat.Prime 877 := by norm_num

private theorem prime_929 : Nat.Prime 929 := by norm_num

private theorem prime_941 : Nat.Prime 941 := by norm_num

private theorem prime_967 : Nat.Prime 967 := by norm_num

private theorem prime_1069 : Nat.Prime 1069 := by norm_num

private theorem prime_1181 : Nat.Prime 1181 := by norm_num

private theorem prime_1229 : Nat.Prime 1229 := by norm_num

private theorem prime_1237 : Nat.Prime 1237 := by norm_num

private theorem prime_1399 : Nat.Prime 1399 := by norm_num

private theorem prime_1493 : Nat.Prime 1493 := by norm_num

private theorem prime_1543 : Nat.Prime 1543 := by norm_num

private theorem prime_1549 : Nat.Prime 1549 := by norm_num

private theorem prime_1609 : Nat.Prime 1609 := by norm_num

private theorem prime_1613 : Nat.Prime 1613 := by norm_num

private theorem prime_1721 : Nat.Prime 1721 := by norm_num

private theorem prime_1759 : Nat.Prime 1759 := by norm_num

private theorem prime_1789 : Nat.Prime 1789 := by norm_num

private theorem prime_1823 : Nat.Prime 1823 := by norm_num

private theorem prime_1867 : Nat.Prime 1867 := by norm_num

private theorem prime_2029 : Nat.Prime 2029 := by norm_num

private theorem prime_2069 : Nat.Prime 2069 := by norm_num

private theorem prime_2131 : Nat.Prime 2131 := by norm_num

private theorem prime_2137 : Nat.Prime 2137 := by norm_num

private theorem prime_2203 : Nat.Prime 2203 := by norm_num

private theorem prime_2287 : Nat.Prime 2287 := by norm_num

private theorem prime_2351 : Nat.Prime 2351 := by norm_num

private theorem prime_2383 : Nat.Prime 2383 := by norm_num

private theorem prime_2389 : Nat.Prime 2389 := by norm_num

private theorem prime_2473 : Nat.Prime 2473 := by norm_num

private theorem prime_2617 : Nat.Prime 2617 := by norm_num

private theorem prime_2621 : Nat.Prime 2621 := by norm_num

private theorem prime_2699 : Nat.Prime 2699 := by norm_num

private theorem prime_2713 : Nat.Prime 2713 := by norm_num

private theorem prime_2803 : Nat.Prime 2803 := by norm_num

private theorem prime_2851 : Nat.Prime 2851 := by norm_num

private theorem prime_3019 : Nat.Prime 3019 := by norm_num

private theorem prime_3067 : Nat.Prime 3067 := by norm_num

private theorem prime_3079 : Nat.Prime 3079 := by norm_num

private theorem prime_3121 : Nat.Prime 3121 := by norm_num

private theorem prime_3187 : Nat.Prime 3187 := by norm_num

private theorem prime_3217 : Nat.Prime 3217 := by norm_num

private theorem prime_3491 : Nat.Prime 3491 := by norm_num

private theorem prime_3517 : Nat.Prime 3517 := by norm_num

private theorem prime_3719 : Nat.Prime 3719 := by norm_num

private theorem prime_3769 : Nat.Prime 3769 := by norm_num

private theorem prime_4057 : Nat.Prime 4057 := by norm_num

private theorem prime_4231 : Nat.Prime 4231 := by norm_num

private theorem prime_4409 : Nat.Prime 4409 := by norm_num

private theorem prime_4447 : Nat.Prime 4447 := by norm_num

private theorem prime_4729 : Nat.Prime 4729 := by norm_num

private theorem prime_5233 : Nat.Prime 5233 := by norm_num

private theorem prime_5569 : Nat.Prime 5569 := by norm_num

private theorem prime_5737 : Nat.Prime 5737 := by norm_num

private theorem prime_6343 : Nat.Prime 6343 := by norm_num

private theorem prime_6451 : Nat.Prime 6451 := by norm_num

private theorem prime_6481 : Nat.Prime 6481 := by norm_num

private theorem prime_6883 : Nat.Prime 6883 := by norm_num

private theorem prime_7109 : Nat.Prime 7109 := by norm_num

private theorem prime_7151 : Nat.Prime 7151 := by norm_num

private theorem prime_7177 : Nat.Prime 7177 := by norm_num

private theorem prime_7297 : Nat.Prime 7297 := by norm_num

private theorem prime_7307 : Nat.Prime 7307 := by norm_num

private theorem prime_7369 : Nat.Prime 7369 := by norm_num

private theorem prime_7591 : Nat.Prime 7591 := by norm_num

private theorem prime_7681 : Nat.Prime 7681 := by norm_num

private theorem prime_8461 : Nat.Prime 8461 := by norm_num

private theorem prime_8539 : Nat.Prime 8539 := by norm_num

private theorem prime_8737 : Nat.Prime 8737 := by norm_num

private theorem prime_8779 : Nat.Prime 8779 := by norm_num

private theorem prime_8893 : Nat.Prime 8893 := by norm_num

private theorem prime_10037 : Nat.Prime 10037 := by norm_num

private theorem prime_10937 : Nat.Prime 10937 := by norm_num

private theorem prime_12289 : Nat.Prime 12289 := by norm_num

private theorem prime_12413 : Nat.Prime 12413 := by norm_num

private theorem prime_13171 : Nat.Prime 13171 := by norm_num

private theorem prime_14221 : Nat.Prime 14221 := by norm_num

private theorem prime_14561 : Nat.Prime 14561 := by norm_num

private theorem prime_14929 : Nat.Prime 14929 := by norm_num

private theorem prime_15289 : Nat.Prime 15289 := by norm_num

private theorem prime_15361 : Nat.Prime 15361 := by norm_num

private theorem prime_16193 : Nat.Prime 16193 := by norm_num

private theorem prime_16651 : Nat.Prime 16651 := by norm_num

private theorem prime_16921 : Nat.Prime 16921 := by norm_num

private theorem prime_17029 : Nat.Prime 17029 := by norm_num

private theorem prime_18427 : Nat.Prime 18427 := by norm_num

private theorem prime_19009 : Nat.Prime 19009 := by norm_num

private theorem prime_19759 : Nat.Prime 19759 := by norm_num

private theorem prime_20359 : Nat.Prime 20359 := by norm_num

private theorem prime_24197 : Nat.Prime 24197 := by norm_num

private theorem prime_25981 : Nat.Prime 25981 := by norm_num

private theorem prime_27961 : Nat.Prime 27961 := by norm_num

private theorem prime_28603 : Nat.Prime 28603 := by norm_num

private theorem prime_31769 : Nat.Prime 31769 := by norm_num

private theorem prime_32563 : Nat.Prime 32563 := by norm_num

private theorem prime_33301 : Nat.Prime 33301 := by norm_num

private theorem prime_33703 : Nat.Prime 33703 := by norm_num

private theorem prime_34369 : Nat.Prime 34369 := by norm_num

private theorem prime_37189 : Nat.Prime 37189 := by norm_num

private theorem prime_41453 : Nat.Prime 41453 := by norm_num

private theorem prime_44089 : Nat.Prime 44089 := by norm_num

private theorem prime_45697 : Nat.Prime 45697 := by norm_num

private theorem prime_46549 : Nat.Prime 46549 := by norm_num

private theorem prime_49031 : Nat.Prime 49031 := by norm_num

private theorem prime_50077 : Nat.Prime 50077 := by norm_num

private theorem prime_53197 : Nat.Prime 53197 := by norm_num

private theorem prime_54577 : Nat.Prime 54577 := by norm_num

private theorem prime_61333 : Nat.Prime 61333 := by norm_num

private theorem prime_66601 : Nat.Prime 66601 := by norm_num

private theorem prime_68311 : Nat.Prime 68311 := by norm_num

private theorem prime_68737 : Nat.Prime 68737 := by norm_num

private theorem prime_70051 : Nat.Prime 70051 := by norm_num

private theorem prime_76801 : Nat.Prime 76801 := by norm_num

private theorem prime_79111 : Nat.Prime 79111 := by norm_num

private theorem prime_87793 : Nat.Prime 87793 := by norm_num

private theorem prime_90313 : Nat.Prime 90313 := by norm_num

private theorem prime_93097 : Nat.Prime 93097 := by norm_num

private theorem prime_100153 : Nat.Prime 100153 := by norm_num

private theorem prime_100501 : Nat.Prime 100501 := by norm_num

private theorem prime_101917 : Nat.Prime 101917 := by norm_num

private theorem prime_124171 : Nat.Prime 124171 := by norm_num

private theorem prime_127819 : Nat.Prime 127819 := by norm_num

private theorem prime_133201 : Nat.Prime 133201 := by norm_num

private theorem prime_158071 : Nat.Prime 158071 := by norm_num

private theorem prime_167911 : Nat.Prime 167911 := by norm_num

private theorem prime_174931 : Nat.Prime 174931 := by norm_num

private theorem prime_174991 : Nat.Prime 174991 := by norm_num

private theorem prime_189223 : Nat.Prime 189223 := by norm_num

private theorem prime_205129 : Nat.Prime 205129 := by norm_num

private theorem prime_223133 : Nat.Prime 223133 := by norm_num

private theorem prime_255637 : Nat.Prime 255637 := by norm_num

private theorem prime_275201 : Nat.Prime 275201 := by norm_num

private theorem prime_281971 : Nat.Prime 281971 := by norm_num

private theorem prime_289189 : Nat.Prime 289189 := by norm_num

private theorem prime_344693 : Nat.Prime 344693 := by norm_num

private theorem prime_362053 : Nat.Prime 362053 := by norm_num

private theorem prime_379963 : Nat.Prime 379963 := by norm_num

private theorem prime_387151 : Nat.Prime 387151 := by norm_num

private theorem prime_398581 : Nat.Prime 398581 := by norm_num

private theorem prime_410257 : Nat.Prime 410257 := by norm_num

private theorem prime_430697 : Nat.Prime 430697 := by norm_num

private theorem prime_472027 : Nat.Prime 472027 := by norm_num

private theorem prime_490309 : Nat.Prime 490309 := by norm_num

private theorem prime_570461 : Nat.Prime 570461 := by norm_num

private theorem prime_582937 : Nat.Prime 582937 := by norm_num

private theorem prime_659671 : Nat.Prime 659671 := by norm_num

private theorem prime_852197 : Nat.Prime 852197 := by norm_num

private theorem prime_892531 : Nat.Prime 892531 := by norm_num

private theorem prime_956353 : Nat.Prime 956353 := by norm_num

private theorem prime_993367 : Nat.Prime 993367 := by norm_num

private theorem prime_1107553 : Nat.Prime 1107553 := by norm_num

private theorem prime_1164811 : Nat.Prime 1164811 := by norm_num

private theorem prime_1614913 : Nat.Prime 1614913 := by norm_num

private theorem prime_2088869 : Nat.Prime 2088869 := by norm_num

private theorem prime_2236879 : Nat.Prime 2236879 := by norm_num

private theorem prime_2313511 : Nat.Prime 2313511 := by norm_num

private theorem prime_2382953 : Nat.Prime 2382953 := by norm_num

private theorem row0 : CoreChains.check 6 5 [19, 37, 73] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_19,prime_37,prime_73,true_and]
  all_goals decide +kernel

private theorem row1 : CoreChains.check 8 7 [97, 193] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_97,prime_193,true_and]
  all_goals decide +kernel

private theorem row2 : CoreChains.check 9 19 [37] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_19,prime_37,true_and]
  all_goals decide +kernel

private theorem row3 : CoreChains.check 10 5 [] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,true_and]
  all_goals decide +kernel

private theorem row4 : CoreChains.check 12 7 [41, 6481] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_41,prime_6481,true_and]
  all_goals decide +kernel

private theorem row5 : CoreChains.check 14 5 [29] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_29,true_and]
  all_goals decide +kernel

private theorem row6 : CoreChains.check 15 31 [61] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_31,prime_61,true_and]
  all_goals decide +kernel

private theorem row7 : CoreChains.check 17 7 [13, 103, 307] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_13,prime_103,prime_307,true_and]
  all_goals decide +kernel

private theorem row8 : CoreChains.check 21 7 [] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,true_and]
  all_goals decide +kernel

private theorem row9 : CoreChains.check 22 5 [59, 3067, 570461] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_59,prime_3067,prime_570461,true_and]
  all_goals decide +kernel

private theorem row10 : CoreChains.check 28 7 [41, 3121, 430697] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_41,prime_3121,prime_430697,true_and]
  all_goals decide +kernel

private theorem row11 : CoreChains.check 31 7 [41, 1721, 6883] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_41,prime_1721,prime_6883,true_and]
  all_goals decide +kernel

private theorem row12 : CoreChains.check 33 7 [83, 331, 661] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_83,prime_331,prime_661,true_and]
  all_goals decide +kernel

private theorem row13 : CoreChains.check 34 5 [8539, 68311, 956353] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_8539,prime_68311,prime_956353,true_and]
  all_goals decide +kernel

private theorem row14 : CoreChains.check 37 17 [271, 18427] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_17,prime_271,prime_18427,true_and]
  all_goals decide +kernel

private theorem row15 : CoreChains.check 39 79 [157] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_79,prime_157,true_and]
  all_goals decide +kernel

private theorem row16 : CoreChains.check 44 7 [41, 2382953] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_41,prime_2382953,true_and]
  all_goals decide +kernel

private theorem row17 : CoreChains.check 47 23 [4231, 8461, 16921] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_23,prime_4231,prime_8461,prime_16921,true_and]
  all_goals decide +kernel

private theorem row18 : CoreChains.check 48 7 [97, 3491, 76801] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_97,prime_3491,prime_76801,true_and]
  all_goals decide +kernel

private theorem row19 : CoreChains.check 55 13 [6343, 659671] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_13,prime_6343,prime_659671,true_and]
  all_goals decide +kernel

private theorem row20 : CoreChains.check 57 7 [3079] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_3079,true_and]
  all_goals decide +kernel

private theorem row21 : CoreChains.check 58 5 [2069, 12413] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_2069,prime_12413,true_and]
  all_goals decide +kernel

private theorem row22 : CoreChains.check 69 7 [139] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_139,true_and]
  all_goals decide +kernel

private theorem row23 : CoreChains.check 71 7 [13, 41, 2131] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_13,prime_41,prime_2131,true_and]
  all_goals decide +kernel

private theorem row24 : CoreChains.check 74 5 [149] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_149,true_and]
  all_goals decide +kernel

private theorem row25 : CoreChains.check 76 5 [59, 353, 31769] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_59,prime_353,prime_31769,true_and]
  all_goals decide +kernel

private theorem row26 : CoreChains.check 82 5 [2088869] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_2088869,true_and]
  all_goals decide +kernel

private theorem row27 : CoreChains.check 83 5 [499] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_499,true_and]
  all_goals decide +kernel

private theorem row28 : CoreChains.check 86 5 [29, 173] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_29,prime_173,true_and]
  all_goals decide +kernel

private theorem row29 : CoreChains.check 87 5 [349] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_349,true_and]
  all_goals decide +kernel

private theorem row30 : CoreChains.check 91 17 [8737, 398581] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_17,prime_8737,prime_398581,true_and]
  all_goals decide +kernel

private theorem row31 : CoreChains.check 95 31 [61, 2851] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_31,prime_61,prime_2851,true_and]
  all_goals decide +kernel

private theorem row32 : CoreChains.check 96 5 [89, 7297, 34369, 68737] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_89,prime_7297,prime_34369,prime_68737,true_and]
  all_goals decide +kernel

private theorem row33 : CoreChains.check 100 7 [13, 181, 16651, 33301, 66601, 133201] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_13,prime_181,prime_16651,prime_33301,prime_66601,prime_133201,true_and]
  all_goals decide +kernel

private theorem row34 : CoreChains.check 101 7 [13, 7307, 379963] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_13,prime_7307,prime_379963,true_and]
  all_goals decide +kernel

private theorem row35 : CoreChains.check 106 5 [269, 1613, 6451, 90313] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_269,prime_1613,prime_6451,prime_90313,true_and]
  all_goals decide +kernel

private theorem row36 : CoreChains.check 107 7 [50077, 100153] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_50077,prime_100153,true_and]
  all_goals decide +kernel

private theorem row37 : CoreChains.check 112 5 [19, 37, 73, 809, 14561, 45697] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_19,prime_37,prime_73,prime_809,prime_14561,prime_45697,true_and]
  all_goals decide +kernel

private theorem row38 : CoreChains.check 113 7 [2351, 362053] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_2351,prime_362053,true_and]
  all_goals decide +kernel

private theorem row39 : CoreChains.check 116 7 [13, 41, 233] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_13,prime_41,prime_233,true_and]
  all_goals decide +kernel

private theorem row40 : CoreChains.check 121 7 [13, 727] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_13,prime_727,true_and]
  all_goals decide +kernel

private theorem row41 : CoreChains.check 125 31 [61, 100501] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_31,prime_61,prime_100501,true_and]
  all_goals decide +kernel

private theorem row42 : CoreChains.check 128 5 [139, 15289, 275201] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_139,prime_15289,prime_275201,true_and]
  all_goals decide +kernel

private theorem row43 : CoreChains.check 129 5 [1549] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_1549,true_and]
  all_goals decide +kernel

private theorem row44 : CoreChains.check 133 23 [137, 547, 2851] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_23,prime_137,prime_547,prime_2851,true_and]
  all_goals decide +kernel

private theorem row45 : CoreChains.check 134 5 [269] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_269,true_and]
  all_goals decide +kernel

private theorem row46 : CoreChains.check 143 67 [53197] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_67,prime_53197,true_and]
  all_goals decide +kernel

private theorem row47 : CoreChains.check 146 7 [293] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_293,true_and]
  all_goals decide +kernel

private theorem row48 : CoreChains.check 148 5 [19, 37, 73, 205129, 410257] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_19,prime_37,prime_73,prime_205129,prime_410257,true_and]
  all_goals decide +kernel

private theorem row49 : CoreChains.check 151 5 [199, 472027] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_199,prime_472027,true_and]
  all_goals decide +kernel

private theorem row50 : CoreChains.check 161 11 [967] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_11,prime_967,true_and]
  all_goals decide +kernel

private theorem row51 : CoreChains.check 164 41 [] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_41,true_and]
  all_goals decide +kernel

private theorem row52 : CoreChains.check 169 5 [29, 2029, 4057] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_29,prime_2029,prime_4057,true_and]
  all_goals decide +kernel

private theorem row53 : CoreChains.check 173 5 [19, 37, 839, 124171, 993367] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_19,prime_37,prime_839,prime_124171,prime_993367,true_and]
  all_goals decide +kernel

private theorem row54 : CoreChains.check 176 5 [59, 353, 19009] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_59,prime_353,prime_19009,true_and]
  all_goals decide +kernel

private theorem row55 : CoreChains.check 177 7 [797, 3187] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_797,prime_3187,true_and]
  all_goals decide +kernel

private theorem row56 : CoreChains.check 183 7 [189223] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_189223,true_and]
  all_goals decide +kernel

private theorem row57 : CoreChains.check 193 5 [19, 139, 151, 167911] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_19,prime_139,prime_151,prime_167911,true_and]
  all_goals decide +kernel

private theorem row58 : CoreChains.check 194 5 [389] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_389,true_and]
  all_goals decide +kernel

private theorem row59 : CoreChains.check 199 5 [239, 2389] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_239,prime_2389,true_and]
  all_goals decide +kernel

private theorem row60 : CoreChains.check 201 7 [32563] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_32563,true_and]
  all_goals decide +kernel

private theorem row61 : CoreChains.check 205 11 [33703, 1164811] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_11,prime_33703,prime_1164811,true_and]
  all_goals decide +kernel

private theorem row62 : CoreChains.check 208 61 [1614913] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_61,prime_1614913,true_and]
  all_goals decide +kernel

private theorem row63 : CoreChains.check 209 5 [439, 8779] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_439,prime_8779,true_and]
  all_goals decide +kernel

private theorem row64 : CoreChains.check 211 5 [3719, 37189, 223133, 892531] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_3719,prime_37189,prime_223133,prime_892531,true_and]
  all_goals decide +kernel

private theorem row65 : CoreChains.check 214 5 [7109, 582937] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_7109,prime_582937,true_and]
  all_goals decide +kernel

private theorem row66 : CoreChains.check 218 2617 [5233] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_2617,prime_5233,true_and]
  all_goals decide +kernel

private theorem row67 : CoreChains.check 219 439 [877] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_439,prime_877,true_and]
  all_goals decide +kernel

private theorem row68 : CoreChains.check 224 5 [449] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_449,true_and]
  all_goals decide +kernel

private theorem row69 : CoreChains.check 226 5 [59, 2713] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_59,prime_2713,true_and]
  all_goals decide +kernel

private theorem row70 : CoreChains.check 227 5 [149, 7151, 28603] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_149,prime_7151,prime_28603,true_and]
  all_goals decide +kernel

private theorem row71 : CoreChains.check 233 5 [1399] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_1399,true_and]
  all_goals decide +kernel

private theorem row72 : CoreChains.check 236 7 [41, 87793] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_41,prime_87793,true_and]
  all_goals decide +kernel

private theorem row73 : CoreChains.check 237 7 [13, 14221] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_13,prime_14221,true_and]
  all_goals decide +kernel

private theorem row74 : CoreChains.check 241 5 [449, 281971] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_449,prime_281971,true_and]
  all_goals decide +kernel

private theorem row75 : CoreChains.check 245 31 [61, 433, 174931] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_31,prime_61,prime_433,prime_174931,true_and]
  all_goals decide +kernel

private theorem row76 : CoreChains.check 247 5 [139, 389, 4447, 8893, 101917] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_139,prime_389,prime_4447,prime_8893,prime_101917,true_and]
  all_goals decide +kernel

private theorem row77 : CoreChains.check 253 7 [13, 83, 331, 661, 7591] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_13,prime_83,prime_331,prime_661,prime_7591,true_and]
  all_goals decide +kernel

private theorem row78 : CoreChains.check 254 5 [509] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_509,true_and]
  all_goals decide +kernel

private theorem row79 : CoreChains.check 256 5 [1229, 12289] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_1229,prime_12289,true_and]
  all_goals decide +kernel

private theorem row80 : CoreChains.check 257 7 [97, 193, 1543] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_97,prime_193,prime_1543,true_and]
  all_goals decide +kernel

private theorem row81 : CoreChains.check 262 5 [19, 2621] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_19,prime_2621,true_and]
  all_goals decide +kernel

private theorem row82 : CoreChains.check 263 7 [83, 127819, 255637] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_83,prime_127819,prime_255637,true_and]
  all_goals decide +kernel

private theorem row83 : CoreChains.check 267 1069 [2137] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_1069,prime_2137,true_and]
  all_goals decide +kernel

private theorem row84 : CoreChains.check 268 7 [41, 1609, 3217] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_41,prime_1609,prime_3217,true_and]
  all_goals decide +kernel

private theorem row85 : CoreChains.check 269 7 [13, 61333] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_13,prime_61333,true_and]
  all_goals decide +kernel

private theorem row86 : CoreChains.check 274 5 [29, 344693] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_29,prime_344693,true_and]
  all_goals decide +kernel

private theorem row87 : CoreChains.check 278 5 [29, 79111, 1107553] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_29,prime_79111,prime_1107553,true_and]
  all_goals decide +kernel

private theorem row88 : CoreChains.check 284 5 [19, 569] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_19,prime_569,true_and]
  all_goals decide +kernel

private theorem row89 : CoreChains.check 287 11 [27961, 33703, 2236879] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_11,prime_27961,prime_33703,prime_2236879,true_and]
  all_goals decide +kernel

private theorem row90 : CoreChains.check 293 1759 [3517] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_1759,prime_3517,true_and]
  all_goals decide +kernel

private theorem row91 : CoreChains.check 299 7 [97, 7177] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_97,prime_7177,true_and]
  all_goals decide +kernel

private theorem row92 : CoreChains.check 305 61 [] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_61,true_and]
  all_goals decide +kernel

private theorem row93 : CoreChains.check 307 5 [19, 1823, 7369, 10937, 174991] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_19,prime_1823,prime_7369,prime_10937,prime_174991,true_and]
  all_goals decide +kernel

private theorem row94 : CoreChains.check 309 619 [1237, 2473] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_619,prime_1237,prime_2473,true_and]
  all_goals decide +kernel

private theorem row95 : CoreChains.check 311 7 [13, 83, 467, 1493, 1867, 14929] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_13,prime_83,prime_467,prime_1493,prime_1867,prime_14929,true_and]
  all_goals decide +kernel

private theorem row96 : CoreChains.check 314 5 [29, 173, 852197] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_29,prime_173,prime_852197,true_and]
  all_goals decide +kernel

private theorem row97 : CoreChains.check 320 7681 [15361] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7681,prime_15361,true_and]
  all_goals decide +kernel

private theorem row98 : CoreChains.check 325 19 [151, 398581] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_19,prime_151,prime_398581,true_and]
  all_goals decide +kernel

private theorem row99 : CoreChains.check 326 5 [109, 653] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_109,prime_653,true_and]
  all_goals decide +kernel

private theorem row100 : CoreChains.check 335 11 [289189, 2313511] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_11,prime_289189,prime_2313511,true_and]
  all_goals decide +kernel

private theorem row101 : CoreChains.check 338 5 [19, 113, 677] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_19,prime_113,prime_677,true_and]
  all_goals decide +kernel

private theorem row102 : CoreChains.check 352 5 [2699, 16193] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_2699,prime_16193,true_and]
  all_goals decide +kernel

private theorem row103 : CoreChains.check 367 5 [19, 29, 2203] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_19,prime_29,prime_2203,true_and]
  all_goals decide +kernel

private theorem row104 : CoreChains.check 377 5 [509, 20359] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_509,prime_20359,true_and]
  all_goals decide +kernel

private theorem row105 : CoreChains.check 379 5 [29, 79, 157, 941, 54577] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_29,prime_79,prime_157,prime_941,prime_54577,true_and]
  all_goals decide +kernel

private theorem row106 : CoreChains.check 381 7 [13, 2287] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_13,prime_2287,true_and]
  all_goals decide +kernel

private theorem row107 : CoreChains.check 386 5 [239, 10037] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_239,prime_10037,true_and]
  all_goals decide +kernel

private theorem row108 : CoreChains.check 394 5 [4729] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_4729,true_and]
  all_goals decide +kernel

private theorem row109 : CoreChains.check 397 5 [149, 2383] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_149,prime_2383,true_and]
  all_goals decide +kernel

private theorem row110 : CoreChains.check 398 5 [19, 797] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_19,prime_797,true_and]
  all_goals decide +kernel

private theorem row111 : CoreChains.check 411 7 [13, 103, 823] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_13,prime_103,prime_823,true_and]
  all_goals decide +kernel

private theorem row112 : CoreChains.check 427 23 [137, 367, 547] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_23,prime_137,prime_367,prime_547,true_and]
  all_goals decide +kernel

private theorem row113 : CoreChains.check 428 7 [13, 41, 857] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_13,prime_41,prime_857,true_and]
  all_goals decide +kernel

private theorem row114 : CoreChains.check 431 5 [46549, 93097] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_46549,prime_93097,true_and]
  all_goals decide +kernel

private theorem row115 : CoreChains.check 433 11 [197, 1181, 25981] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_11,prime_197,prime_1181,prime_25981,true_and]
  all_goals decide +kernel

private theorem row116 : CoreChains.check 439 5 [19, 37, 89, 13171] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_19,prime_37,prime_89,prime_13171,true_and]
  all_goals decide +kernel

private theorem row117 : CoreChains.check 445 5 [19, 37, 109, 24197, 387151] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_19,prime_37,prime_109,prime_24197,prime_387151,true_and]
  all_goals decide +kernel

private theorem row118 : CoreChains.check 447 5 [179, 1789] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_179,prime_1789,true_and]
  all_goals decide +kernel

private theorem row119 : CoreChains.check 449 5 [19, 227, 49031, 490309] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_19,prime_227,prime_49031,prime_490309,true_and]
  all_goals decide +kernel

private theorem row120 : CoreChains.check 464 5 [929, 5569] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_929,prime_5569,true_and]
  all_goals decide +kernel

private theorem row121 : CoreChains.check 467 7 [13, 83, 701, 2803, 70051] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_13,prime_83,prime_701,prime_2803,prime_70051,true_and]
  all_goals decide +kernel

private theorem row122 : CoreChains.check 471 5 [29, 3769] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_29,prime_3769,true_and]
  all_goals decide +kernel

private theorem row123 : CoreChains.check 473 7 [13, 83, 331, 661, 17029] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_13,prime_83,prime_331,prime_661,prime_17029,true_and]
  all_goals decide +kernel

private theorem row124 : CoreChains.check 478 5 [19, 5737] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_19,prime_5737,true_and]
  all_goals decide +kernel

private theorem row125 : CoreChains.check 479 5 [19, 19759, 158071] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_19,prime_19759,prime_158071,true_and]
  all_goals decide +kernel

private theorem row126 : CoreChains.check 482 7 [41453] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_7,prime_41453,true_and]
  all_goals decide +kernel

private theorem row127 : CoreChains.check 501 5 [4409, 44089] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_4409,prime_44089,true_and]
  all_goals decide +kernel

private theorem row128 : CoreChains.check 503 5 [19, 151, 3019] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_19,prime_151,prime_3019,true_and]
  all_goals decide +kernel

private theorem row129 : CoreChains.check 511 5 [59, 439, 3067] = true := by
  simp only [CoreChains.check,CoreChains.chainOK,prime_5,prime_59,prime_439,prime_3067,true_and]
  all_goals decide +kernel

private def batch0 : List Row := [
  (6,5,[19, 37, 73]),
  (8,7,[97, 193]),
  (9,19,[37]),
  (10,5,[]),
  (12,7,[41, 6481]),
  (14,5,[29])]

private theorem ok0 : batch0.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row0,Bool.and_eq_true_iff.mpr ⟨row1,Bool.and_eq_true_iff.mpr ⟨row2,Bool.and_eq_true_iff.mpr ⟨row3,Bool.and_eq_true_iff.mpr ⟨row4,Bool.and_eq_true_iff.mpr ⟨row5,rfl⟩⟩⟩⟩⟩⟩

private def batch1 : List Row := [
  (15,31,[61]),
  (17,7,[13, 103, 307]),
  (21,7,[]),
  (22,5,[59, 3067, 570461]),
  (28,7,[41, 3121, 430697]),
  (31,7,[41, 1721, 6883])]

private theorem ok1 : batch1.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row6,Bool.and_eq_true_iff.mpr ⟨row7,Bool.and_eq_true_iff.mpr ⟨row8,Bool.and_eq_true_iff.mpr ⟨row9,Bool.and_eq_true_iff.mpr ⟨row10,Bool.and_eq_true_iff.mpr ⟨row11,rfl⟩⟩⟩⟩⟩⟩

private def batch2 : List Row := [
  (33,7,[83, 331, 661]),
  (34,5,[8539, 68311, 956353]),
  (37,17,[271, 18427]),
  (39,79,[157]),
  (44,7,[41, 2382953]),
  (47,23,[4231, 8461, 16921])]

private theorem ok2 : batch2.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row12,Bool.and_eq_true_iff.mpr ⟨row13,Bool.and_eq_true_iff.mpr ⟨row14,Bool.and_eq_true_iff.mpr ⟨row15,Bool.and_eq_true_iff.mpr ⟨row16,Bool.and_eq_true_iff.mpr ⟨row17,rfl⟩⟩⟩⟩⟩⟩

private def batch3 : List Row := [
  (48,7,[97, 3491, 76801]),
  (55,13,[6343, 659671]),
  (57,7,[3079]),
  (58,5,[2069, 12413]),
  (69,7,[139]),
  (71,7,[13, 41, 2131])]

private theorem ok3 : batch3.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row18,Bool.and_eq_true_iff.mpr ⟨row19,Bool.and_eq_true_iff.mpr ⟨row20,Bool.and_eq_true_iff.mpr ⟨row21,Bool.and_eq_true_iff.mpr ⟨row22,Bool.and_eq_true_iff.mpr ⟨row23,rfl⟩⟩⟩⟩⟩⟩

private def batch4 : List Row := [
  (74,5,[149]),
  (76,5,[59, 353, 31769]),
  (82,5,[2088869]),
  (83,5,[499]),
  (86,5,[29, 173]),
  (87,5,[349])]

private theorem ok4 : batch4.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row24,Bool.and_eq_true_iff.mpr ⟨row25,Bool.and_eq_true_iff.mpr ⟨row26,Bool.and_eq_true_iff.mpr ⟨row27,Bool.and_eq_true_iff.mpr ⟨row28,Bool.and_eq_true_iff.mpr ⟨row29,rfl⟩⟩⟩⟩⟩⟩

private def batch5 : List Row := [
  (91,17,[8737, 398581]),
  (95,31,[61, 2851]),
  (96,5,[89, 7297, 34369, 68737]),
  (100,7,[13, 181, 16651, 33301, 66601, 133201]),
  (101,7,[13, 7307, 379963]),
  (106,5,[269, 1613, 6451, 90313])]

private theorem ok5 : batch5.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row30,Bool.and_eq_true_iff.mpr ⟨row31,Bool.and_eq_true_iff.mpr ⟨row32,Bool.and_eq_true_iff.mpr ⟨row33,Bool.and_eq_true_iff.mpr ⟨row34,Bool.and_eq_true_iff.mpr ⟨row35,rfl⟩⟩⟩⟩⟩⟩

private def batch6 : List Row := [
  (107,7,[50077, 100153]),
  (112,5,[19, 37, 73, 809, 14561, 45697]),
  (113,7,[2351, 362053]),
  (116,7,[13, 41, 233]),
  (121,7,[13, 727]),
  (125,31,[61, 100501])]

private theorem ok6 : batch6.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row36,Bool.and_eq_true_iff.mpr ⟨row37,Bool.and_eq_true_iff.mpr ⟨row38,Bool.and_eq_true_iff.mpr ⟨row39,Bool.and_eq_true_iff.mpr ⟨row40,Bool.and_eq_true_iff.mpr ⟨row41,rfl⟩⟩⟩⟩⟩⟩

private def batch7 : List Row := [
  (128,5,[139, 15289, 275201]),
  (129,5,[1549]),
  (133,23,[137, 547, 2851]),
  (134,5,[269]),
  (143,67,[53197]),
  (146,7,[293])]

private theorem ok7 : batch7.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row42,Bool.and_eq_true_iff.mpr ⟨row43,Bool.and_eq_true_iff.mpr ⟨row44,Bool.and_eq_true_iff.mpr ⟨row45,Bool.and_eq_true_iff.mpr ⟨row46,Bool.and_eq_true_iff.mpr ⟨row47,rfl⟩⟩⟩⟩⟩⟩

private def batch8 : List Row := [
  (148,5,[19, 37, 73, 205129, 410257]),
  (151,5,[199, 472027]),
  (161,11,[967]),
  (164,41,[]),
  (169,5,[29, 2029, 4057]),
  (173,5,[19, 37, 839, 124171, 993367])]

private theorem ok8 : batch8.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row48,Bool.and_eq_true_iff.mpr ⟨row49,Bool.and_eq_true_iff.mpr ⟨row50,Bool.and_eq_true_iff.mpr ⟨row51,Bool.and_eq_true_iff.mpr ⟨row52,Bool.and_eq_true_iff.mpr ⟨row53,rfl⟩⟩⟩⟩⟩⟩

private def batch9 : List Row := [
  (176,5,[59, 353, 19009]),
  (177,7,[797, 3187]),
  (183,7,[189223]),
  (193,5,[19, 139, 151, 167911]),
  (194,5,[389]),
  (199,5,[239, 2389])]

private theorem ok9 : batch9.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row54,Bool.and_eq_true_iff.mpr ⟨row55,Bool.and_eq_true_iff.mpr ⟨row56,Bool.and_eq_true_iff.mpr ⟨row57,Bool.and_eq_true_iff.mpr ⟨row58,Bool.and_eq_true_iff.mpr ⟨row59,rfl⟩⟩⟩⟩⟩⟩

private def batch10 : List Row := [
  (201,7,[32563]),
  (205,11,[33703, 1164811]),
  (208,61,[1614913]),
  (209,5,[439, 8779]),
  (211,5,[3719, 37189, 223133, 892531]),
  (214,5,[7109, 582937])]

private theorem ok10 : batch10.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row60,Bool.and_eq_true_iff.mpr ⟨row61,Bool.and_eq_true_iff.mpr ⟨row62,Bool.and_eq_true_iff.mpr ⟨row63,Bool.and_eq_true_iff.mpr ⟨row64,Bool.and_eq_true_iff.mpr ⟨row65,rfl⟩⟩⟩⟩⟩⟩

private def batch11 : List Row := [
  (218,2617,[5233]),
  (219,439,[877]),
  (224,5,[449]),
  (226,5,[59, 2713]),
  (227,5,[149, 7151, 28603]),
  (233,5,[1399])]

private theorem ok11 : batch11.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row66,Bool.and_eq_true_iff.mpr ⟨row67,Bool.and_eq_true_iff.mpr ⟨row68,Bool.and_eq_true_iff.mpr ⟨row69,Bool.and_eq_true_iff.mpr ⟨row70,Bool.and_eq_true_iff.mpr ⟨row71,rfl⟩⟩⟩⟩⟩⟩

private def batch12 : List Row := [
  (236,7,[41, 87793]),
  (237,7,[13, 14221]),
  (241,5,[449, 281971]),
  (245,31,[61, 433, 174931]),
  (247,5,[139, 389, 4447, 8893, 101917]),
  (253,7,[13, 83, 331, 661, 7591])]

private theorem ok12 : batch12.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row72,Bool.and_eq_true_iff.mpr ⟨row73,Bool.and_eq_true_iff.mpr ⟨row74,Bool.and_eq_true_iff.mpr ⟨row75,Bool.and_eq_true_iff.mpr ⟨row76,Bool.and_eq_true_iff.mpr ⟨row77,rfl⟩⟩⟩⟩⟩⟩

private def batch13 : List Row := [
  (254,5,[509]),
  (256,5,[1229, 12289]),
  (257,7,[97, 193, 1543]),
  (262,5,[19, 2621]),
  (263,7,[83, 127819, 255637]),
  (267,1069,[2137])]

private theorem ok13 : batch13.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row78,Bool.and_eq_true_iff.mpr ⟨row79,Bool.and_eq_true_iff.mpr ⟨row80,Bool.and_eq_true_iff.mpr ⟨row81,Bool.and_eq_true_iff.mpr ⟨row82,Bool.and_eq_true_iff.mpr ⟨row83,rfl⟩⟩⟩⟩⟩⟩

private def batch14 : List Row := [
  (268,7,[41, 1609, 3217]),
  (269,7,[13, 61333]),
  (274,5,[29, 344693]),
  (278,5,[29, 79111, 1107553]),
  (284,5,[19, 569]),
  (287,11,[27961, 33703, 2236879])]

private theorem ok14 : batch14.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row84,Bool.and_eq_true_iff.mpr ⟨row85,Bool.and_eq_true_iff.mpr ⟨row86,Bool.and_eq_true_iff.mpr ⟨row87,Bool.and_eq_true_iff.mpr ⟨row88,Bool.and_eq_true_iff.mpr ⟨row89,rfl⟩⟩⟩⟩⟩⟩

private def batch15 : List Row := [
  (293,1759,[3517]),
  (299,7,[97, 7177]),
  (305,61,[]),
  (307,5,[19, 1823, 7369, 10937, 174991]),
  (309,619,[1237, 2473]),
  (311,7,[13, 83, 467, 1493, 1867, 14929])]

private theorem ok15 : batch15.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row90,Bool.and_eq_true_iff.mpr ⟨row91,Bool.and_eq_true_iff.mpr ⟨row92,Bool.and_eq_true_iff.mpr ⟨row93,Bool.and_eq_true_iff.mpr ⟨row94,Bool.and_eq_true_iff.mpr ⟨row95,rfl⟩⟩⟩⟩⟩⟩

private def batch16 : List Row := [
  (314,5,[29, 173, 852197]),
  (320,7681,[15361]),
  (325,19,[151, 398581]),
  (326,5,[109, 653]),
  (335,11,[289189, 2313511]),
  (338,5,[19, 113, 677])]

private theorem ok16 : batch16.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row96,Bool.and_eq_true_iff.mpr ⟨row97,Bool.and_eq_true_iff.mpr ⟨row98,Bool.and_eq_true_iff.mpr ⟨row99,Bool.and_eq_true_iff.mpr ⟨row100,Bool.and_eq_true_iff.mpr ⟨row101,rfl⟩⟩⟩⟩⟩⟩

private def batch17 : List Row := [
  (352,5,[2699, 16193]),
  (367,5,[19, 29, 2203]),
  (377,5,[509, 20359]),
  (379,5,[29, 79, 157, 941, 54577]),
  (381,7,[13, 2287]),
  (386,5,[239, 10037])]

private theorem ok17 : batch17.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row102,Bool.and_eq_true_iff.mpr ⟨row103,Bool.and_eq_true_iff.mpr ⟨row104,Bool.and_eq_true_iff.mpr ⟨row105,Bool.and_eq_true_iff.mpr ⟨row106,Bool.and_eq_true_iff.mpr ⟨row107,rfl⟩⟩⟩⟩⟩⟩

private def batch18 : List Row := [
  (394,5,[4729]),
  (397,5,[149, 2383]),
  (398,5,[19, 797]),
  (411,7,[13, 103, 823]),
  (427,23,[137, 367, 547]),
  (428,7,[13, 41, 857])]

private theorem ok18 : batch18.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row108,Bool.and_eq_true_iff.mpr ⟨row109,Bool.and_eq_true_iff.mpr ⟨row110,Bool.and_eq_true_iff.mpr ⟨row111,Bool.and_eq_true_iff.mpr ⟨row112,Bool.and_eq_true_iff.mpr ⟨row113,rfl⟩⟩⟩⟩⟩⟩

private def batch19 : List Row := [
  (431,5,[46549, 93097]),
  (433,11,[197, 1181, 25981]),
  (439,5,[19, 37, 89, 13171]),
  (445,5,[19, 37, 109, 24197, 387151]),
  (447,5,[179, 1789]),
  (449,5,[19, 227, 49031, 490309])]

private theorem ok19 : batch19.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row114,Bool.and_eq_true_iff.mpr ⟨row115,Bool.and_eq_true_iff.mpr ⟨row116,Bool.and_eq_true_iff.mpr ⟨row117,Bool.and_eq_true_iff.mpr ⟨row118,Bool.and_eq_true_iff.mpr ⟨row119,rfl⟩⟩⟩⟩⟩⟩

private def batch20 : List Row := [
  (464,5,[929, 5569]),
  (467,7,[13, 83, 701, 2803, 70051]),
  (471,5,[29, 3769]),
  (473,7,[13, 83, 331, 661, 17029]),
  (478,5,[19, 5737]),
  (479,5,[19, 19759, 158071])]

private theorem ok20 : batch20.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row120,Bool.and_eq_true_iff.mpr ⟨row121,Bool.and_eq_true_iff.mpr ⟨row122,Bool.and_eq_true_iff.mpr ⟨row123,Bool.and_eq_true_iff.mpr ⟨row124,Bool.and_eq_true_iff.mpr ⟨row125,rfl⟩⟩⟩⟩⟩⟩

private def batch21 : List Row := [
  (482,7,[41453]),
  (501,5,[4409, 44089]),
  (503,5,[19, 151, 3019]),
  (511,5,[59, 439, 3067])]

private theorem ok21 : batch21.all valid=true :=
  Bool.and_eq_true_iff.mpr ⟨row126,Bool.and_eq_true_iff.mpr ⟨row127,Bool.and_eq_true_iff.mpr ⟨row128,Bool.and_eq_true_iff.mpr ⟨row129,rfl⟩⟩⟩⟩

def rows : List Row := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12 ++ batch13 ++ batch14 ++ batch15 ++ batch16 ++ batch17 ++ batch18 ++ batch19 ++ batch20 ++ batch21

private theorem join_ok {a b : List Row} (ha : a.all valid=true) (hb : b.all valid=true) :
    (a++b).all valid=true := by simp only [List.all_append,ha,hb,Bool.and_self]

theorem checked : rows.all valid=true :=
  join_ok (join_ok (join_ok (join_ok (join_ok (join_ok (join_ok (join_ok (join_ok (join_ok (join_ok (join_ok (join_ok (join_ok (join_ok (join_ok (join_ok (join_ok (join_ok (join_ok (join_ok (ok0) ok1) ok2) ok3) ok4) ok5) ok6) ok7) ok8) ok9) ok10) ok11) ok12) ok13) ok14) ok15) ok16) ok17) ok18) ok19) ok20) ok21

def covered (e : ℕ) := rows.any (fun r => e%(2*r.1)==r.1)

theorem size : rows.length=130 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem first_512 : ((List.range 513).filter covered).length=352 := by decide +kernel

theorem pure_impossible {a e : ℕ} {S : Finset ℕ} (h : covered e=true) (hS : ∀ p∈S,p.Prime) :
    CoreChains.unitaryFactor (2^a*3^e)*(∏ p∈S,(1+p)) ≠ 2*(2^a*3^e)*(∏ p∈S,p) := by
  obtain ⟨r,mem,form⟩ := List.any_eq_true.mp h
  have cert := List.all_eq_true.mp checked r mem
  have congr : e%(2*r.1)=r.1 := beq_iff_eq.mp form
  have eq : e=r.1*(2*(e/(2*r.1))+1) := by
    calc e = e%(2*r.1)+(2*r.1)*(e/(2*r.1)) := (Nat.mod_add_div ..).symm
         _ = _ := by rw [congr]; ring
  have blocked := CoreChains.pure (a:=a) (k:=e/(2*r.1)) cert hS
  simpa only [← eq] using blocked

#print axioms checked
#print axioms first_512
#print axioms pure_impossible
end CoreExponentTable
