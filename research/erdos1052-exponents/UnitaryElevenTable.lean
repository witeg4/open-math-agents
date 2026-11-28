import UnitaryEleven
import ModularTwo
import PrimeFactorial

/-! Numerically checked seed obstructions in the exponent-eleven branch. -/
namespace UnitaryElevenTable
open Finset UnitaryEleven
abbrev Record := ℕ × ℕ × ℕ

def valid (w : Record) : Prop :=
  1000<w.1 ∧ w.1≤200000 ∧ w.1.Prime ∧ w.1%3=1 ∧ 661<w.2.1 ∧
    w.2.1.Prime ∧ w.2.1∣2^w.1+1 ∧ w.2.2∈forced ∧ w.2.2∣w.2.1+1

def fast (w : Record) : Bool :=
  PrimeFactorial.check w.1 && PrimeFactorial.check w.2.1 &&
    decide (1000<w.1 ∧ w.1≤200000 ∧ w.1%3=1 ∧ 661<w.2.1 ∧
      (ModularTwo.value w.2.1 w.1+1)%w.2.1=0 ∧ w.2.2∈forced ∧ w.2.2∣w.2.1+1)

theorem sound {w : Record} (h : fast w=true) : valid w := by
  obtain ⟨primes,rest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp primes
  obtain ⟨lo,hi,mo,pb,seed,fo,edge⟩ := of_decide_eq_true rest
  have div : w.2.1∣2^w.1+1 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rwa [ModularTwo.correct, Nat.mod_add_mod] at seed
  exact ⟨lo,hi,PrimeFactorial.sound a,mo,pb,PrimeFactorial.sound b,div,fo,edge⟩



def group000 : List Record := [
  (1279,706009,17), (1699,118931,17), (1789,42937,7), (2029,3019153,67)
]

set_option maxRecDepth 8000 in
private theorem group000_ok : group000.all fast = true := by decide +kernel

def group001 : List Record := [
  (2203,13219,661), (2239,107473,17), (2347,14083,7), (2689,26891,83)
]

set_option maxRecDepth 8000 in
private theorem group001_ok : group001.all fast = true := by decide +kernel

def group002 : List Record := [
  (2851,17107,7), (3037,48593,7), (3061,275491,7), (3121,181019,7)
]

set_option maxRecDepth 8000 in
private theorem group002_ok : group002.all fast = true := by decide +kernel

def group003 : List Record := [
  (3307,152123,7), (3457,55313,7), (3511,1537819,17), (3547,21283,17)
]

set_option maxRecDepth 8000 in
private theorem group003_ok : group003.all fast = true := by decide +kernel

def group004 : List Record := [
  (3673,440761,7), (3691,22147,7), (3709,3538387,7), (3727,797579,7)
]

set_option maxRecDepth 8000 in
private theorem group004_ok : group004.all fast = true := by decide +kernel

def group005 : List Record := [
  (4027,2673929,17), (4051,89123,7), (4099,2164273,7), (4201,67217,17)
]

set_option maxRecDepth 8000 in
private theorem group005_ok : group005.all fast = true := by decide +kernel

def group006 : List Record := [
  (4273,4922497,7), (4327,173081,7), (4441,79939,7), (4483,2716699,7)
]

set_option maxRecDepth 8000 in
private theorem group006_ok : group006.all fast = true := by decide +kernel

def group007 : List Record := [
  (4729,113497,67), (4801,2237267,17), (4813,48131,7), (4957,198281,7)
]

set_option maxRecDepth 8000 in
private theorem group007_ok : group007.all fast = true := by decide +kernel

def group008 : List Record := [
  (5569,133657,7), (5779,404531,661), (5827,268043,7), (6337,215459,7)
]

set_option maxRecDepth 8000 in
private theorem group008_ok : group008.all fast = true := by decide +kernel

def group009 : List Record := [
  (6691,107057,7), (6793,67931,17), (6823,150107,7), (6961,125299,7)
]

set_option maxRecDepth 8000 in
private theorem group009_ok : group009.all fast = true := by decide +kernel

def group010 : List Record := [
  (7159,859081,7), (7333,175993,7), (7573,121169,7), (7873,2598091,7)
]

set_option maxRecDepth 8000 in
private theorem group010_ok : group010.all fast = true := by decide +kernel

def group011 : List Record := [
  (7933,1665931,17), (7963,1082969,7), (8011,817123,7), (8167,522689,7)
]

set_option maxRecDepth 8000 in
private theorem group011_ok : group011.all fast = true := by decide +kernel

def group012 : List Record := [
  (8377,552883,67), (8467,2286091,17), (8677,86771,7), (9433,2414849,17)
]

set_option maxRecDepth 8000 in
private theorem group012_ok : group012.all fast = true := by decide +kernel

def group013 : List Record := [
  (9649,4033283,17), (9769,234457,7), (10357,248569,67), (10651,3387019,7)
]

set_option maxRecDepth 8000 in
private theorem group013_ok : group013.all fast = true := by decide +kernel

def group014 : List Record := [
  (11311,3981473,7), (11527,737729,7), (11587,556177,7), (11953,191249,17)
]

set_option maxRecDepth 8000 in
private theorem group014_ok : group014.all fast = true := by decide +kernel

def group015 : List Record := [
  (12007,72043,83), (12241,2472683,17), (12289,122891,7), (12373,3761393,83)
]

set_option maxRecDepth 8000 in
private theorem group015_ok : group015.all fast = true := by decide +kernel

def group016 : List Record := [
  (12721,2035361,7), (12763,76579,7), (13297,132971,7), (13381,133811,7)
]

set_option maxRecDepth 8000 in
private theorem group016_ok : group016.all fast = true := by decide +kernel

def group017 : List Record := [
  (14389,604339,67), (14437,2078929,17), (15061,150611,7), (15427,1943803,67)
]

set_option maxRecDepth 8000 in
private theorem group017_ok : group017.all fast = true := by decide +kernel

def group018 : List Record := [
  (15919,636761,7), (16381,163811,17), (16411,2757049,67), (16417,1444697,83)
]

set_option maxRecDepth 8000 in
private theorem group018_ok : group018.all fast = true := by decide +kernel

def group019 : List Record := [
  (16729,301123,83), (16903,912763,17), (17011,680441,17), (17107,102643,67)
]

set_option maxRecDepth 8000 in
private theorem group019_ok : group019.all fast = true := by decide +kernel

def group020 : List Record := [
  (17467,104803,7), (17827,106963,17), (17971,107827,7), (18481,1774177,7)
]

set_option maxRecDepth 8000 in
private theorem group020_ok : group020.all fast = true := by decide +kernel

def group021 : List Record := [
  (18541,3003643,7), (18913,302609,7), (19507,1248449,7), (19597,195971,7)
]

set_option maxRecDepth 8000 in
private theorem group021_ok : group021.all fast = true := by decide +kernel

def group022 : List Record := [
  (19759,1066987,17), (20173,3711833,331), (20593,329489,7), (20641,4664867,17)
]

set_option maxRecDepth 8000 in
private theorem group022_ok : group022.all fast = true := by decide +kernel

def group023 : List Record := [
  (20743,124459,7), (21139,4185523,83), (21157,1861817,7), (21517,344273,7)
]

set_option maxRecDepth 8000 in
private theorem group023_ok : group023.all fast = true := by decide +kernel

def group024 : List Record := [
  (21799,1918313,17), (22003,132019,7), (22111,132667,17), (22963,2158523,17)
]

set_option maxRecDepth 8000 in
private theorem group024_ok : group024.all fast = true := by decide +kernel

def group025 : List Record := [
  (23071,369137,17), (23311,3869627,7), (23539,941561,17), (24469,244691,7)
]

set_option maxRecDepth 8000 in
private theorem group025_ok : group025.all fast = true := by decide +kernel

def group026 : List Record := [
  (24691,148147,7), (25147,150883,67), (25717,411473,7), (25747,4274003,17)
]

set_option maxRecDepth 8000 in
private theorem group026_ok : group026.all fast = true := by decide +kernel

def group027 : List Record := [
  (25867,155203,7), (25951,155707,67), (26017,4162721,17), (26041,3593659,7)
]

set_option maxRecDepth 8000 in
private theorem group027_ok : group027.all fast = true := by decide +kernel

def group028 : List Record := [
  (26371,158227,7), (26821,268211,7), (26947,161683,83), (27763,444209,67)
]

set_option maxRecDepth 8000 in
private theorem group028_ok : group028.all fast = true := by decide +kernel

def group029 : List Record := [
  (29641,2608409,7), (29959,1198361,67), (29989,299891,67), (30013,1980859,7)
]

set_option maxRecDepth 8000 in
private theorem group029_ok : group029.all fast = true := by decide +kernel

def group030 : List Record := [
  (30757,492113,7), (31051,496817,7), (31237,4498129,7), (31327,187963,7)
]

set_option maxRecDepth 8000 in
private theorem group030_ok : group030.all fast = true := by decide +kernel

def group031 : List Record := [
  (31393,1255721,17), (31687,2218091,17), (32401,518417,83), (32443,778633,17)
]

set_option maxRecDepth 8000 in
private theorem group031_ok : group031.all fast = true := by decide +kernel

def group032 : List Record := [
  (32569,325691,83), (32779,721139,17), (32941,527057,7), (33289,798937,7)
]

set_option maxRecDepth 8000 in
private theorem group032_ok : group032.all fast = true := by decide +kernel

def group033 : List Record := [
  (33751,2430073,83), (33811,1352441,7), (33889,1626673,7), (34147,3278113,7)
]

set_option maxRecDepth 8000 in
private theorem group033_ok : group033.all fast = true := by decide +kernel

def group034 : List Record := [
  (34267,205603,7), (34603,207619,7), (34807,1601123,7), (34981,2868443,17)
]

set_option maxRecDepth 8000 in
private theorem group034_ok : group034.all fast = true := by decide +kernel

def group035 : List Record := [
  (35023,210139,7), (35461,567377,7), (35671,1070131,7), (35863,215179,7)
]

set_option maxRecDepth 8000 in
private theorem group035_ok : group035.all fast = true := by decide +kernel

def group036 : List Record := [
  (36229,362291,7), (36541,1461641,7), (37783,906793,7), (38629,695323,7)
]

set_option maxRecDepth 8000 in
private theorem group036_ok : group036.all fast = true := by decide +kernel

def group037 : List Record := [
  (38917,2568523,7), (39367,629873,7), (39409,4492627,7), (40177,401771,7)
]

set_option maxRecDepth 8000 in
private theorem group037_ok : group037.all fast = true := by decide +kernel

def group038 : List Record := [
  (40429,404291,7), (40759,2608577,67), (41719,1251571,7), (41887,251323,83)
]

set_option maxRecDepth 8000 in
private theorem group038_ok : group038.all fast = true := by decide +kernel

def group039 : List Record := [
  (41911,251467,7), (42331,253987,7), (42499,4334899,67), (43201,2073649,67)
]

set_option maxRecDepth 8000 in
private theorem group039_ok : group039.all fast = true := by decide +kernel

def group040 : List Record := [
  (44029,1496987,83), (44263,265579,7), (44293,1063033,7), (45751,1372531,7)
]

set_option maxRecDepth 8000 in
private theorem group040_ok : group040.all fast = true := by decide +kernel

def group041 : List Record := [
  (46237,4161331,331), (46477,1115449,7), (46633,746129,17), (46663,1866521,7)
]

set_option maxRecDepth 8000 in
private theorem group041_ok : group041.all fast = true := by decide +kernel

def group042 : List Record := [
  (47497,2279857,7), (47581,856459,17), (48817,488171,17), (49333,3255979,7)
]

set_option maxRecDepth 8000 in
private theorem group042_ok : group042.all fast = true := by decide +kernel

def group043 : List Record := [
  (50227,2410897,7), (50263,301579,17), (51487,2059481,17), (52639,1263337,17)
]

set_option maxRecDepth 8000 in
private theorem group043_ok : group043.all fast = true := by decide +kernel

def group044 : List Record := [
  (53377,2562097,7), (54361,869777,7), (55441,4546163,7), (55663,890609,7)
]

set_option maxRecDepth 8000 in
private theorem group044_ok : group044.all fast = true := by decide +kernel

def group045 : List Record := [
  (55903,894449,67), (56053,560531,7), (56101,1009819,7), (57097,1370329,83)
]

set_option maxRecDepth 8000 in
private theorem group045_ok : group045.all fast = true := by decide +kernel

def group046 : List Record := [
  (57781,1040059,17), (58171,2675867,17), (58237,582371,7), (58543,351259,7)
]

set_option maxRecDepth 8000 in
private theorem group046_ok : group046.all fast = true := by decide +kernel

def group047 : List Record := [
  (58657,586571,7), (58711,352267,7), (59077,590771,7), (59443,951089,7)
]

set_option maxRecDepth 8000 in
private theorem group047_ok : group047.all fast = true := by decide +kernel

def group048 : List Record := [
  (59473,2378921,7), (61261,612611,17), (61543,984689,7), (61723,1481353,7)
]

set_option maxRecDepth 8000 in
private theorem group048_ok : group048.all fast = true := by decide +kernel

def group049 : List Record := [
  (62773,1506553,7), (63601,1017617,7), (63727,382363,17), (64081,1153459,7)
]

set_option maxRecDepth 8000 in
private theorem group049_ok : group049.all fast = true := by decide +kernel

def group050 : List Record := [
  (64237,2569481,17), (64627,1551049,67), (64633,2197523,7), (65371,1438163,7)
]

set_option maxRecDepth 8000 in
private theorem group050_ok : group050.all fast = true := by decide +kernel

def group051 : List Record := [
  (65557,4195649,83), (66403,1460867,67), (66643,1466147,17), (67477,674771,7)
]

set_option maxRecDepth 8000 in
private theorem group051_ok : group051.all fast = true := by decide +kernel

def group052 : List Record := [
  (67789,677891,17), (67801,1084817,7), (69127,414763,7), (69877,1257787,7)
]

set_option maxRecDepth 8000 in
private theorem group052_ok : group052.all fast = true := by decide +kernel

def group053 : List Record := [
  (70783,2123491,7), (70921,709211,7), (71143,426859,7), (71347,2853881,331)
]

set_option maxRecDepth 8000 in
private theorem group053_ok : group053.all fast = true := by decide +kernel

def group054 : List Record := [
  (71437,2428859,7), (71809,1292563,67), (71917,1150673,7), (72889,728891,17)
]

set_option maxRecDepth 8000 in
private theorem group054_ok : group054.all fast = true := by decide +kernel

def group055 : List Record := [
  (72937,729371,7), (73243,439459,7), (73471,3379667,17), (74383,2975321,7)
]

set_option maxRecDepth 8000 in
private theorem group055_ok : group055.all fast = true := by decide +kernel

def group056 : List Record := [
  (74869,748691,7), (75289,752891,7), (75571,2267131,7), (76771,3685009,7)
]

set_option maxRecDepth 8000 in
private theorem group056_ok : group056.all fast = true := by decide +kernel

def group057 : List Record := [
  (77101,3238243,67), (77377,1238033,7), (77527,465163,7), (77743,1243889,17)
]

set_option maxRecDepth 8000 in
private theorem group057_ok : group057.all fast = true := by decide +kernel

def group058 : List Record := [
  (78157,2657339,7), (78427,2352811,7), (78571,3614267,17), (78781,1418059,7)
]

set_option maxRecDepth 8000 in
private theorem group058_ok : group058.all fast = true := by decide +kernel

def group059 : List Record := [
  (80329,1927897,7), (80749,807491,7), (82153,3286121,7), (82723,496339,83)
]

set_option maxRecDepth 8000 in
private theorem group059_ok : group059.all fast = true := by decide +kernel

def group060 : List Record := [
  (82759,1820699,17), (82963,1327409,7), (83077,1495387,17), (83299,2498971,7)
]

set_option maxRecDepth 8000 in
private theorem group060_ok : group060.all fast = true := by decide +kernel

def group061 : List Record := [
  (85447,512683,67), (85933,3437321,7), (86491,1383857,7), (88843,2665291,7)
]

set_option maxRecDepth 8000 in
private theorem group061_ok : group061.all fast = true := by decide +kernel

def group062 : List Record := [
  (89203,535219,7), (89821,898211,17), (89983,1439729,17), (91309,3652361,7)
]

set_option maxRecDepth 8000 in
private theorem group062_ok : group062.all fast = true := by decide +kernel

def group063 : List Record := [
  (91423,4205459,17), (91807,550843,7), (91951,2758531,7), (92143,2027147,17)
]

set_option maxRecDepth 8000 in
private theorem group063_ok : group063.all fast = true := by decide +kernel

def group064 : List Record := [
  (92173,2212153,7), (93901,939011,17), (94531,567187,17), (94603,2081267,7)
]

set_option maxRecDepth 8000 in
private theorem group064_ok : group064.all fast = true := by decide +kernel

def group065 : List Record := [
  (95107,570643,331), (95143,570859,17), (95317,953171,83), (95569,4587313,17)
]

set_option maxRecDepth 8000 in
private theorem group065_ok : group065.all fast = true := by decide +kernel

def group066 : List Record := [
  (95731,1531697,7), (96457,964571,7), (96703,580219,67), (97387,3895481,17)
]

set_option maxRecDepth 8000 in
private theorem group066_ok : group066.all fast = true := by decide +kernel

def group067 : List Record := [
  (99391,2186603,7), (99559,2190299,7), (99787,4789777,7), (100069,1000691,7)
]

set_option maxRecDepth 8000 in
private theorem group067_ok : group067.all fast = true := by decide +kernel

def group068 : List Record := [
  (100267,3008011,7), (101293,1012931,83), (101527,609163,67), (101917,2446009,83)
]

set_option maxRecDepth 8000 in
private theorem group068_ok : group068.all fast = true := by decide +kernel

def group069 : List Record := [
  (102079,4083161,17), (102367,3071011,67), (102451,1639217,7), (102871,1645937,7)
]

set_option maxRecDepth 8000 in
private theorem group069_ok : group069.all fast = true := by decide +kernel

def group070 : List Record := [
  (104911,629467,7), (105277,2526649,7), (105691,2325203,7), (106363,638179,17)
]

set_option maxRecDepth 8000 in
private theorem group070_ok : group070.all fast = true := by decide +kernel

def group071 : List Record := [
  (106591,639547,7), (106663,2559913,7), (106921,1924579,7), (107089,1927603,7)
]

set_option maxRecDepth 8000 in
private theorem group071_ok : group071.all fast = true := by decide +kernel

def group072 : List Record := [
  (107377,2577049,7), (107647,4305881,7), (107761,1939699,17), (107857,4314281,7)
]

set_option maxRecDepth 8000 in
private theorem group072_ok : group072.all fast = true := by decide +kernel

def group073 : List Record := [
  (108247,1731953,7), (108517,1953307,7), (108751,3262531,7), (109141,1091411,7)
]

set_option maxRecDepth 8000 in
private theorem group073_ok : group073.all fast = true := by decide +kernel

def group074 : List Record := [
  (110479,2430539,7), (110881,4435241,7), (113143,678859,7), (113227,679363,7)
]

set_option maxRecDepth 8000 in
private theorem group074_ok : group074.all fast = true := by decide +kernel

def group075 : List Record := [
  (114013,2736313,7), (114193,3882563,7), (114913,1149131,17), (114967,689803,331)
]

set_option maxRecDepth 8000 in
private theorem group075_ok : group075.all fast = true := by decide +kernel

def group076 : List Record := [
  (119179,3575371,17), (119653,4068203,7), (119881,1918097,7), (120091,1921457,7)
]

set_option maxRecDepth 8000 in
private theorem group076_ok : group076.all fast = true := by decide +kernel

def group077 : List Record := [
  (120397,1203971,7), (122599,4903961,7), (122869,1228691,17), (124759,2744699,7)
]

set_option maxRecDepth 8000 in
private theorem group077_ok : group077.all fast = true := by decide +kernel

def group078 : List Record := [
  (125131,750787,17), (125149,2252683,7), (127399,3821971,7), (127423,764539,7)
]

set_option maxRecDepth 8000 in
private theorem group078_ok : group078.all fast = true := by decide +kernel

def group079 : List Record := [
  (127579,3061897,7), (129049,1290491,7), (129553,3109273,7), (130957,3142969,67)
]

set_option maxRecDepth 8000 in
private theorem group079_ok : group079.all fast = true := by decide +kernel

def group080 : List Record := [
  (131293,1312931,67), (131317,1313171,7), (131731,2898083,7), (131893,2110289,7)
]

set_option maxRecDepth 8000 in
private theorem group080_ok : group080.all fast = true := by decide +kernel

def group081 : List Record := [
  (132541,2385739,7), (133321,2133137,7), (133723,802339,7), (135463,2167409,7)
]

set_option maxRecDepth 8000 in
private theorem group081_ok : group081.all fast = true := by decide +kernel

def group082 : List Record := [
  (135571,813427,7), (135757,2172113,7), (137983,827899,17), (139801,1398011,17)
]

set_option maxRecDepth 8000 in
private theorem group082_ok : group082.all fast = true := by decide +kernel

def group083 : List Record := [
  (140191,841147,7), (140401,2527219,17), (140473,2247569,17), (140587,2249393,7)
]

set_option maxRecDepth 8000 in
private theorem group083_ok : group083.all fast = true := by decide +kernel

def group084 : List Record := [
  (143881,2589859,7), (145063,2321009,17), (145459,4363771,7), (145903,4377091,17)
]

set_option maxRecDepth 8000 in
private theorem group084_ok : group084.all fast = true := by decide +kernel

def group085 : List Record := [
  (145987,875923,7), (146299,4388971,7), (146347,878083,17), (146857,3524569,7)
]

set_option maxRecDepth 8000 in
private theorem group085_ok : group085.all fast = true := by decide +kernel

def group086 : List Record := [
  (149491,4484731,7), (150427,902563,17), (150847,3620329,7), (151357,2724427,7)
]

set_option maxRecDepth 8000 in
private theorem group086_ok : group086.all fast = true := by decide +kernel

def group087 : List Record := [
  (151507,2424113,7), (151717,2427473,7), (152311,3350843,7), (153067,3673609,67)
]

set_option maxRecDepth 8000 in
private theorem group087_ok : group087.all fast = true := by decide +kernel

def group088 : List Record := [
  (153427,2454833,17), (153991,3387803,7), (153997,1539971,7), (154159,3391499,17)
]

set_option maxRecDepth 8000 in
private theorem group088_ok : group088.all fast = true := by decide +kernel

def group089 : List Record := [
  (154417,1544171,7), (154579,3400739,7), (155509,3732217,7), (155833,2493329,7)
]

set_option maxRecDepth 8000 in
private theorem group089_ok : group089.all fast = true := by decide +kernel

def group090 : List Record := [
  (157273,1572731,7), (157351,3461723,7), (157363,944179,17), (157411,944467,7)
]

set_option maxRecDepth 8000 in
private theorem group090_ok : group090.all fast = true := by decide +kernel

def group091 : List Record := [
  (157771,3470963,7), (159667,3832009,7), (160183,961099,7), (160627,963763,17)
]

set_option maxRecDepth 8000 in
private theorem group091_ok : group091.all fast = true := by decide +kernel

def group092 : List Record := [
  (161149,2900683,83), (164911,989467,17), (165037,1650371,83), (165883,3981193,7)
]

set_option maxRecDepth 8000 in
private theorem group092_ok : group092.all fast = true := by decide +kernel

def group093 : List Record := [
  (166429,1664291,7), (167017,1670171,7), (167911,1007467,7), (169483,2711729,7)
]

set_option maxRecDepth 8000 in
private theorem group093_ok : group093.all fast = true := by decide +kernel

def group094 : List Record := [
  (172633,4143193,83), (173683,1042099,17), (174367,4184809,7), (174481,2791697,7)
]

set_option maxRecDepth 8000 in
private theorem group094_ok : group094.all fast = true := by decide +kernel

def group095 : List Record := [
  (175993,2815889,7), (177337,1773371,17), (177601,1776011,7), (178933,2862929,7)
]

set_option maxRecDepth 8000 in
private theorem group095_ok : group095.all fast = true := by decide +kernel

def group096 : List Record := [
  (179119,4298857,17), (179173,1791731,17), (179581,1795811,17), (179671,1078027,7)
]

set_option maxRecDepth 8000 in
private theorem group096_ok : group096.all fast = true := by decide +kernel

def group097 : List Record := [
  (179779,3955139,7), (180001,3240019,7), (180007,1080043,17), (180337,1803371,67)
]

set_option maxRecDepth 8000 in
private theorem group097_ok : group097.all fast = true := by decide +kernel

def group098 : List Record := [
  (182107,1092643,7), (182713,2923409,7), (183511,2936177,7), (185557,2968913,17)
]

set_option maxRecDepth 8000 in
private theorem group098_ok : group098.all fast = true := by decide +kernel

def group099 : List Record := [
  (185917,4462009,7), (187651,1125907,7), (188443,4522633,67), (189307,3028913,7)
]

set_option maxRecDepth 8000 in
private theorem group099_ok : group099.all fast = true := by decide +kernel

def group100 : List Record := [
  (189523,4548553,17), (190207,1141243,17), (191473,3063569,17), (192877,3086033,7)
]

set_option maxRecDepth 8000 in
private theorem group100_ok : group100.all fast = true := by decide +kernel

def group101 : List Record := [
  (196111,3137777,7), (196501,3537019,17), (196663,4326587,7), (196837,4724089,7)
]

set_option maxRecDepth 8000 in
private theorem group101_ok : group101.all fast = true := by decide +kernel

def group102 : List Record := [
  (197647,1185883,7), (197677,1976771,7), (197683,4744393,17), (198349,1983491,17)
]

set_option maxRecDepth 8000 in
private theorem group102_ok : group102.all fast = true := by decide +kernel

structure VerifiedGroup where
  members : List Record
  checked : members.all fast = true

def groups : List VerifiedGroup := [
  ⟨group000, group000_ok⟩, ⟨group001, group001_ok⟩, ⟨group002, group002_ok⟩,
  ⟨group003, group003_ok⟩, ⟨group004, group004_ok⟩, ⟨group005, group005_ok⟩,
  ⟨group006, group006_ok⟩, ⟨group007, group007_ok⟩, ⟨group008, group008_ok⟩,
  ⟨group009, group009_ok⟩, ⟨group010, group010_ok⟩, ⟨group011, group011_ok⟩,
  ⟨group012, group012_ok⟩, ⟨group013, group013_ok⟩, ⟨group014, group014_ok⟩,
  ⟨group015, group015_ok⟩, ⟨group016, group016_ok⟩, ⟨group017, group017_ok⟩,
  ⟨group018, group018_ok⟩, ⟨group019, group019_ok⟩, ⟨group020, group020_ok⟩,
  ⟨group021, group021_ok⟩, ⟨group022, group022_ok⟩, ⟨group023, group023_ok⟩,
  ⟨group024, group024_ok⟩, ⟨group025, group025_ok⟩, ⟨group026, group026_ok⟩,
  ⟨group027, group027_ok⟩, ⟨group028, group028_ok⟩, ⟨group029, group029_ok⟩,
  ⟨group030, group030_ok⟩, ⟨group031, group031_ok⟩, ⟨group032, group032_ok⟩,
  ⟨group033, group033_ok⟩, ⟨group034, group034_ok⟩, ⟨group035, group035_ok⟩,
  ⟨group036, group036_ok⟩, ⟨group037, group037_ok⟩, ⟨group038, group038_ok⟩,
  ⟨group039, group039_ok⟩, ⟨group040, group040_ok⟩, ⟨group041, group041_ok⟩,
  ⟨group042, group042_ok⟩, ⟨group043, group043_ok⟩, ⟨group044, group044_ok⟩,
  ⟨group045, group045_ok⟩, ⟨group046, group046_ok⟩, ⟨group047, group047_ok⟩,
  ⟨group048, group048_ok⟩, ⟨group049, group049_ok⟩, ⟨group050, group050_ok⟩,
  ⟨group051, group051_ok⟩, ⟨group052, group052_ok⟩, ⟨group053, group053_ok⟩,
  ⟨group054, group054_ok⟩, ⟨group055, group055_ok⟩, ⟨group056, group056_ok⟩,
  ⟨group057, group057_ok⟩, ⟨group058, group058_ok⟩, ⟨group059, group059_ok⟩,
  ⟨group060, group060_ok⟩, ⟨group061, group061_ok⟩, ⟨group062, group062_ok⟩,
  ⟨group063, group063_ok⟩, ⟨group064, group064_ok⟩, ⟨group065, group065_ok⟩,
  ⟨group066, group066_ok⟩, ⟨group067, group067_ok⟩, ⟨group068, group068_ok⟩,
  ⟨group069, group069_ok⟩, ⟨group070, group070_ok⟩, ⟨group071, group071_ok⟩,
  ⟨group072, group072_ok⟩, ⟨group073, group073_ok⟩, ⟨group074, group074_ok⟩,
  ⟨group075, group075_ok⟩, ⟨group076, group076_ok⟩, ⟨group077, group077_ok⟩,
  ⟨group078, group078_ok⟩, ⟨group079, group079_ok⟩, ⟨group080, group080_ok⟩,
  ⟨group081, group081_ok⟩, ⟨group082, group082_ok⟩, ⟨group083, group083_ok⟩,
  ⟨group084, group084_ok⟩, ⟨group085, group085_ok⟩, ⟨group086, group086_ok⟩,
  ⟨group087, group087_ok⟩, ⟨group088, group088_ok⟩, ⟨group089, group089_ok⟩,
  ⟨group090, group090_ok⟩, ⟨group091, group091_ok⟩, ⟨group092, group092_ok⟩,
  ⟨group093, group093_ok⟩, ⟨group094, group094_ok⟩, ⟨group095, group095_ok⟩,
  ⟨group096, group096_ok⟩, ⟨group097, group097_ok⟩, ⟨group098, group098_ok⟩,
  ⟨group099, group099_ok⟩, ⟨group100, group100_ok⟩, ⟨group101, group101_ok⟩,
  ⟨group102, group102_ok⟩
]

def rows : List Record := groups.flatMap VerifiedGroup.members

theorem numerical : rows.all fast = true := by
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨g,_,inside⟩ := List.mem_flatMap.mp hw
  exact List.all_eq_true.mp g.checked w inside

set_option maxRecDepth 8000 in
theorem distinct_count : (rows.map Prod.fst).Nodup ∧ rows.length=412 := by decide +kernel

theorem excluded {n d : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (only : OnlyThree n)
    (exponent : n.factorization 3=11) (odd : Odd (padicValNat 2 n))
    (listed : d∈rows.map Prod.fst) : ¬d∣padicValNat 2 n := by
  obtain ⟨w,mem,rfl⟩ := List.mem_map.mp listed
  have check := List.all_eq_true.mp numerical w mem
  obtain ⟨_,_,_,_,big,prime,seed,target,edge⟩ := sound check
  exact forbid perfect only exponent odd big prime seed target edge

#print axioms numerical
#print axioms distinct_count
#print axioms excluded
end UnitaryElevenTable
