import SiblingBase
namespace OMA.P_Erdos1052_z3_e5_fermat33_part2
def x38 : List ℕ := [4111, 257, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y38 : List ℕ := [9343, 8221, 8191, 7591, 1663, 733, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c38 : search [] 1000 x38 y38 8221 (opens x38) (succProd x38) x38.prod (cands x38 8221) = true := by decide +kernel
theorem d38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x38 y38 8221 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c38

def x1126 : List ℕ := [9343, 8191, 257, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y1126 : List ℕ := [7591, 4111, 1663, 733, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c1126 : search [] 1000 x1126 y1126 9343 (opens x1126) (succProd x1126) x1126.prod (cands x1126 9343) = true := by decide +kernel
theorem d1126 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1126 y1126 9343 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c1126

def x1913 : List ℕ := [11743, 8191, 257, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y1913 : List ℕ := [9343, 7591, 4111, 1663, 733, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c1913 : search [] 1000 x1913 y1913 11743 (opens x1913) (succProd x1913) x1913.prod (cands x1913 11743) = true := by decide +kernel
theorem d1913 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1913 y1913 11743 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c1913

def x605 : List ℕ := [257, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y605 : List ℕ := [4111, 1663, 733, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c605 : search [(x1126, y1126, 9343), (x1913, y1913, 11743)] 1000 x605 y605 4097 (opens x605) (succProd x605) x605.prod (cands x605 4097) = true := by decide +kernel
theorem d605 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x605 y605 4097 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d1126 C
    · exact d1913 C) _ _ _ _ (by norm_num) c605

def x3029 : List ℕ := [524287, 131071, 12553, 6277, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y3029 : List ℕ := [98047, 76231, 8191, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c3029 : search [] 1000 x3029 y3029 1048573 (opens x3029) (succProd x3029) x3029.prod (cands x3029 1048573) = true := by decide +kernel
theorem d3029 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3029 y3029 1048573 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c3029

def x4138 : List ℕ := [76231, 9343, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y4138 : List ℕ := [131071, 98047, 71551, 16381, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c4138 : search [] 1000 x4138 y4138 152461 (opens x4138) (succProd x4138) x4138.prod (cands x4138 152461) = true := by decide +kernel
theorem d4138 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4138 y4138 152461 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c4138

def x5412 : List ℕ := [16777183, 4194271, 2096893, 1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y5412 : List ℕ := [219149407, 205695487, 134912671, 109051903, 73269247, 33554167, 12855967, 10196887, 4579327, 1048573, 1008607, 851863, 819493, 803497, 262111, 252151, 76231, 71551, 16381, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c5412 : search [] 1000 x5412 y5412 268434913 (opens x5412) (succProd x5412) x5412.prod (cands x5412 268434913) = true := by decide +kernel
theorem d5412 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5412 y5412 268434913 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c5412

def x5210 : List ℕ := [4194271, 2096893, 1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y5210 : List ℕ := [12855967, 10196887, 4579327, 1048573, 1008607, 851863, 819493, 803497, 262111, 252151, 76231, 71551, 16381, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c5210 : search [(x5412, y5412, 268434913)] 1000 x5210 y5210 16777081 (opens x5210) (succProd x5210) x5210.prod (cands x5210 16777081) = true := by decide +kernel
theorem d5210 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5210 y5210 16777081 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d5412 C) _ _ _ _ (by norm_num) c5210

def x5198 : List ℕ := [1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y5198 : List ℕ := [1048573, 1008607, 851863, 819493, 803497, 262111, 252151, 76231, 71551, 16381, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c5198 : search [(x5210, y5210, 16777081)] 1000 x5198 y5198 1048447 (opens x5198) (succProd x5198) x5198.prod (cands x5198 1048447) = true := by decide +kernel
theorem d5198 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5198 y5198 1048447 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d5210 C) _ _ _ _ (by norm_num) c5198

def x4808 : List ℕ := [524287, 131071, 98047, 9343, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y4808 : List ℕ := [262111, 252151, 76231, 71551, 16381, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c4808 : search [(x5198, y5198, 1048447)] 1000 x4808 y4808 524287 (opens x4808) (succProd x4808) x4808.prod (cands x4808 524287) = true := by decide +kernel
theorem d4808 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4808 y4808 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d5198 C) _ _ _ _ (by norm_num) c4808

def x4800 : List ℕ := [98047, 9343, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y4800 : List ℕ := [76231, 71551, 16381, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c4800 : search [(x4808, y4808, 524287)] 1000 x4800 y4800 98047 (opens x4800) (succProd x4800) x4800.prod (cands x4800 98047) = true := by decide +kernel
theorem d4800 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4800 y4800 98047 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d4808 C) _ _ _ _ (by norm_num) c4800

def x8126 : List ℕ := [131071, 9343, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y8126 : List ℕ := [252151, 98047, 76231, 71551, 16381, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c8126 : search [] 1000 x8126 y8126 131071 (opens x8126) (succProd x8126) x8126.prod (cands x8126 131071) = true := by decide +kernel
theorem d8126 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8126 y8126 131071 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c8126

def x7804 : List ℕ := [9343, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y7804 : List ℕ := [98047, 76231, 71551, 16381, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c7804 : search [(x8126, y8126, 131071)] 1000 x7804 y7804 74737 (opens x7804) (succProd x7804) x7804.prod (cands x7804 74737) = true := by decide +kernel
theorem d7804 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x7804 y7804 74737 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d8126 C) _ _ _ _ (by norm_num) c7804

def x9498 : List ℕ := [25100287, 131071, 50221, 25111, 16381, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y9498 : List ℕ := [27257983, 20393983, 13631383, 4194271, 1568767, 524287, 98047, 76231, 9343, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c9498 : search [] 1000 x9498 y9498 25100287 (opens x9498) (succProd x9498) x9498.prod (cands x9498 25100287) = true := by decide +kernel
theorem d9498 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x9498 y9498 25100287 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c9498

def x9087 : List ℕ := [131071, 50221, 25111, 16381, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y9087 : List ℕ := [4194271, 1568767, 524287, 98047, 76231, 9343, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c9087 : search [(x9498, y9498, 25100287)] 1000 x9087 y9087 8388481 (opens x9087) (succProd x9087) x9087.prod (cands x9087 8388481) = true := by decide +kernel
theorem d9087 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x9087 y9087 8388481 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d9498 C) _ _ _ _ (by norm_num) c9087

def x11274 : List ℕ := [16381, 8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y11274 : List ℕ := [25111, 9343, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c11274 : search [] 1000 x11274 y11274 16381 (opens x11274) (succProd x11274) x11274.prod (cands x11274 16381) = true := by decide +kernel
theorem d11274 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11274 y11274 16381 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c11274

def x9065 : List ℕ := [8191, 733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y9065 : List ℕ := [9343, 7591, 6277, 1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c9065 : search [(x9087, y9087, 8388481), (x11274, y11274, 16381)] 1000 x9065 y9065 16381 (opens x9065) (succProd x9065) x9065.prod (cands x9065 16381) = true := by decide +kernel
theorem d9065 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x9065 y9065 16381 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d9087 C
    · exact d11274 C) _ _ _ _ (by norm_num) c9065

def x2984 : List ℕ := [733, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y2984 : List ℕ := [1663, 1531, 1117, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c2984 : search [(x3029, y3029, 1048573), (x4138, y4138, 152461), (x4800, y4800, 98047), (x7804, y7804, 74737), (x9065, y9065, 16381)] 1000 x2984 y2984 5857 (opens x2984) (succProd x2984) x2984.prod (cands x2984 5857) = true := by decide +kernel
theorem d2984 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2984 y2984 5857 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d3029 C
    · exact d4138 C
    · exact d4800 C
    · exact d7804 C
    · exact d9065 C) _ _ _ _ (by norm_num) c2984

def x13095 : List ℕ := [8191, 1663, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y13095 : List ℕ := [6277, 3061, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c13095 : search [] 1000 x13095 y13095 8191 (opens x13095) (succProd x13095) x13095.prod (cands x13095 8191) = true := by decide +kernel
theorem d13095 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13095 y13095 8191 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c13095

def x13958 : List ℕ := [12241, 11743, 8191, 6277, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y13958 : List ℕ := [24481, 16381, 12553, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c13958 : search [] 1000 x13958 y13958 97921 (opens x13958) (succProd x13958) x13958.prod (cands x13958 97921) = true := by decide +kernel
theorem d13958 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13958 y13958 97921 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c13958

def x15227 : List ℕ := [152671, 131071, 97927, 12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y15227 : List ℕ := [38167, 24481, 16381, 11743, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c15227 : search [] 1000 x15227 y15227 152671 (opens x15227) (succProd x15227) x15227.prod (cands x15227 152671) = true := by decide +kernel
theorem d15227 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15227 y15227 152671 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c15227

def x15225 : List ℕ := [97927, 12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y15225 : List ℕ := [38167, 24481, 16381, 11743, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c15225 : search [(x15227, y15227, 152671)] 1000 x15225 y15225 97927 (opens x15225) (succProd x15225) x15225.prod (cands x15225 97927) = true := by decide +kernel
theorem d15225 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15225 y15225 97927 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d15227 C) _ _ _ _ (by norm_num) c15225

def x16434 : List ℕ := [131071, 12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y16434 : List ℕ := [97927, 38167, 24481, 16381, 11743, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c16434 : search [] 1000 x16434 y16434 131071 (opens x16434) (succProd x16434) x16434.prod (cands x16434 131071) = true := by decide +kernel
theorem d16434 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16434 y16434 131071 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c16434

def x15116 : List ℕ := [12241, 8191, 6277, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y15116 : List ℕ := [11743, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c15116 : search [(x15225, y15225, 97927), (x16434, y16434, 131071)] 1000 x15116 y15116 12241 (opens x15116) (succProd x15116) x15116.prod (cands x15116 12241) = true := by decide +kernel
theorem d15116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15116 y15116 12241 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d15225 C
    · exact d16434 C) _ _ _ _ (by norm_num) c15116

def x13947 : List ℕ := [8191, 6277, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y13947 : List ℕ := [1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c13947 : search [(x13958, y13958, 97921), (x15116, y15116, 12241)] 1000 x13947 y13947 8191 (opens x13947) (succProd x13947) x13947.prod (cands x13947 8191) = true := by decide +kernel
theorem d13947 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13947 y13947 8191 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d13958 C
    · exact d15116 C) _ _ _ _ (by norm_num) c13947

def x19097 : List ℕ := [60727, 12241, 11743, 8191, 7591, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y19097 : List ℕ := [24481, 16381, 6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c19097 : search [] 1000 x19097 y19097 60727 (opens x19097) (succProd x19097) x19097.prod (cands x19097 60727) = true := by decide +kernel
theorem d19097 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x19097 y19097 60727 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c19097

def x18690 : List ℕ := [12241, 11743, 8191, 7591, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y18690 : List ℕ := [16381, 6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c18690 : search [(x19097, y19097, 60727)] 1000 x18690 y18690 24481 (opens x18690) (succProd x18690) x18690.prod (cands x18690 24481) = true := by decide +kernel
theorem d18690 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18690 y18690 24481 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d19097 C) _ _ _ _ (by norm_num) c18690

def x18684 : List ℕ := [7591, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y18684 : List ℕ := [6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c18684 : search [(x18690, y18690, 24481)] 1000 x18684 y18684 7591 (opens x18684) (succProd x18684) x18684.prod (cands x18684 7591) = true := by decide +kernel
theorem d18684 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18684 y18684 7591 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d18690 C) _ _ _ _ (by norm_num) c18684

def x21490 : List ℕ := [16777183, 16158367, 6267367, 4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y21490 : List ℕ := [27257983, 12855967, 4579327, 1048573, 803497, 97927, 71551, 24481, 7591, 6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c21490 : search [] 1000 x21490 y21490 16777183 (opens x21490) (succProd x21490) x21490.prod (cands x21490 16777183) = true := by decide +kernel
theorem d21490 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x21490 y21490 16777183 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c21490

def x22139 : List ℕ := [6267367, 4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y22139 : List ℕ := [16158367, 12855967, 4579327, 1048573, 803497, 97927, 71551, 24481, 7591, 6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c22139 : search [] 1000 x22139 y22139 12534733 (opens x22139) (succProd x22139) x22139.prod (cands x22139 12534733) = true := by decide +kernel
theorem d22139 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x22139 y22139 12534733 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c22139

def x20945 : List ℕ := [6267367, 4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y20945 : List ℕ := [4579327, 1048573, 803497, 97927, 71551, 24481, 7591, 6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c20945 : search [(x21490, y21490, 16777183), (x22139, y22139, 12534733)] 1000 x20945 y20945 12534733 (opens x20945) (succProd x20945) x20945.prod (cands x20945 12534733) = true := by decide +kernel
theorem d20945 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20945 y20945 12534733 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d21490 C
    · exact d22139 C) _ _ _ _ (by norm_num) c20945

def x20846 : List ℕ := [783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y20846 : List ℕ := [1048573, 803497, 97927, 71551, 24481, 7591, 6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c20846 : search [(x20945, y20945, 12534733)] 1000 x20846 y20846 3133681 (opens x20846) (succProd x20846) x20846.prod (cands x20846 3133681) = true := by decide +kernel
theorem d20846 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20846 y20846 3133681 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d20945 C) _ _ _ _ (by norm_num) c20846

def x20677 : List ℕ := [16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y20677 : List ℕ := [71551, 24481, 7591, 6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c20677 : search [(x20846, y20846, 3133681)] 1000 x20677 y20677 65521 (opens x20677) (succProd x20677) x20677.prod (cands x20677 65521) = true := by decide +kernel
theorem d20677 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20677 y20677 65521 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d20846 C) _ _ _ _ (by norm_num) c20677

def x20668 : List ℕ := [9343, 8191, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y20668 : List ℕ := [7591, 6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c20668 : search [(x20677, y20677, 65521)] 1000 x20668 y20668 9343 (opens x20668) (succProd x20668) x20668.prod (cands x20668 9343) = true := by decide +kernel
theorem d20668 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20668 y20668 9343 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d20677 C) _ _ _ _ (by norm_num) c20668

def x24511 : List ℕ := [8191, 6121, 3061, 1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y24511 : List ℕ := [9343, 7591, 6277, 1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c24511 : search [] 1000 x24511 y24511 8191 (opens x24511) (succProd x24511) x24511.prod (cands x24511 8191) = true := by decide +kernel
theorem d24511 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x24511 y24511 8191 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c24511

def x13942 : List ℕ := [1531, 383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y13942 : List ℕ := [1663, 1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c13942 : search [(x13947, y13947, 8191), (x18684, y18684, 7591), (x20668, y20668, 9343), (x24511, y24511, 8191)] 1000 x13942 y13942 3061 (opens x13942) (succProd x13942) x13942.prod (cands x13942 3061) = true := by decide +kernel
theorem d13942 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13942 y13942 3061 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d13947 C
    · exact d18684 C
    · exact d20668 C
    · exact d24511 C) _ _ _ _ (by norm_num) c13942

def x12664 : List ℕ := [383, 73, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y12664 : List ℕ := [1117, 733, 311, 257, 191, 127, 103, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c12664 : search [(x13095, y13095, 8191), (x13942, y13942, 3061)] 1000 x12664 y12664 1529 (opens x12664) (succProd x12664) x12664.prod (cands x12664 1529) = true := by decide +kernel
theorem d12664 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x12664 y12664 1529 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d13095 C
    · exact d13942 C) _ _ _ _ (by norm_num) c12664

def x26910 : List ℕ := [3181, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y26910 : List ℕ := [195071, 156971, 131071, 79103, 76343, 48767, 39551, 26161, 25447, 13183, 11743, 9887, 8807, 8191, 6361, 6143, 4943, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c26910 : search [] 1000 x26910 y26910 203521 (opens x26910) (succProd x26910) x26910.prod (cands x26910 203521) = true := by decide +kernel
theorem d26910 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x26910 y26910 203521 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c26910

def x26329 : List ℕ := [3181, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y26329 : List ℕ := [79103, 76343, 48767, 39551, 26161, 25447, 13183, 11743, 9887, 8807, 8191, 6361, 6143, 4943, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c26329 : search [(x26910, y26910, 203521)] 1000 x26329 y26329 101761 (opens x26329) (succProd x26329) x26329.prod (cands x26329 101761) = true := by decide +kernel
theorem d26329 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x26329 y26329 101761 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d26910 C) _ _ _ _ (by norm_num) c26329

def x27616 : List ℕ := [4127, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y27616 : List ℕ := [11743, 9397, 8191, 7621, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c27616 : search [] 1000 x27616 y27616 8253 (opens x27616) (succProd x27616) x27616.prod (cands x27616 8253) = true := by decide +kernel
theorem d27616 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x27616 y27616 8253 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c27616

def x29624 : List ℕ := [16777183, 1048447, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y29624 : List ℕ := [54001663, 32319487, 27591793, 25161727, 4811647, 4194271, 2096893, 2019967, 1572607, 1209631, 1048573, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c29624 : search [] 1000 x29624 y29624 33554365 (opens x29624) (succProd x29624) x29624.prod (cands x29624 33554365) = true := by decide +kernel
theorem d29624 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29624 y29624 33554365 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c29624

def x30492 : List ℕ := [1048447, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y30492 : List ℕ := [25161727, 16777183, 4811647, 4194271, 2096893, 2019967, 1572607, 1209631, 1048573, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c30492 : search [] 1000 x30492 y30492 16775137 (opens x30492) (succProd x30492) x30492.prod (cands x30492 16775137) = true := by decide +kernel
theorem d30492 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x30492 y30492 16775137 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c30492

def x31216 : List ℕ := [25161727, 1048573, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y31216 : List ℕ := [32319487, 27591793, 6749383, 4811647, 4194271, 2019967, 1572607, 1209631, 1048447, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c31216 : search [] 1000 x31216 y31216 25161727 (opens x31216) (succProd x31216) x31216.prod (cands x31216 25161727) = true := by decide +kernel
theorem d31216 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31216 y31216 25161727 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c31216

def x32157 : List ℕ := [1048573, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y32157 : List ℕ := [27591793, 25161727, 6749383, 4811647, 4194271, 2019967, 1572607, 1209631, 1048447, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c32157 : search [] 1000 x32157 y32157 16777153 (opens x32157) (succProd x32157) x32157.prod (cands x32157 16777153) = true := by decide +kernel
theorem d32157 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x32157 y32157 16777153 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c32157

def x32733 : List ℕ := [1209631, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y32733 : List ℕ := [4194271, 1572607, 1048573, 1048447, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c32733 : search [] 1000 x32733 y32733 2419261 (opens x32733) (succProd x32733) x32733.prod (cands x32733 2419261) = true := by decide +kernel
theorem d32733 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x32733 y32733 2419261 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c32733

def x33447 : List ℕ := [4194271, 1572607, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y33447 : List ℕ := [4811647, 2019967, 1209631, 1048573, 1048447, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c33447 : search [] 1000 x33447 y33447 4194271 (opens x33447) (succProd x33447) x33447.prod (cands x33447 4194271) = true := by decide +kernel
theorem d33447 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x33447 y33447 4194271 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c33447

def x34169 : List ℕ := [1572607, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y34169 : List ℕ := [4194271, 2019967, 1209631, 1048573, 1048447, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c34169 : search [] 1000 x34169 y34169 3145213 (opens x34169) (succProd x34169) x34169.prod (cands x34169 3145213) = true := by decide +kernel
theorem d34169 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x34169 y34169 3145213 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c34169

def x34877 : List ℕ := [2019967, 524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y34877 : List ℕ := [1572607, 1209631, 1048573, 1048447, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c34877 : search [] 1000 x34877 y34877 4039933 (opens x34877) (succProd x34877) x34877.prod (cands x34877 4039933) = true := by decide +kernel
theorem d34877 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x34877 y34877 4039933 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c34877

def x31068 : List ℕ := [524287, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y31068 : List ℕ := [1048447, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c31068 : search [(x31216, y31216, 25161727), (x32157, y32157, 16777153), (x32733, y32733, 2419261), (x33447, y33447, 4194271), (x34169, y34169, 3145213), (x34877, y34877, 4039933)] 1000 x31068 y31068 1048573 (opens x31068) (succProd x31068) x31068.prod (cands x31068 1048573) = true := by decide +kernel
theorem d31068 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31068 y31068 1048573 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d31216 C
    · exact d32157 C
    · exact d32733 C
    · exact d33447 C
    · exact d34169 C
    · exact d34877 C) _ _ _ _ (by norm_num) c31068

def x36238 : List ℕ := [1209631, 1048447, 131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y36238 : List ℕ := [566911, 524287, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c36238 : search [] 1000 x36238 y36238 1209631 (opens x36238) (succProd x36238) x36238.prod (cands x36238 1209631) = true := by decide +kernel
theorem d36238 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x36238 y36238 1209631 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c36238

def x35961 : List ℕ := [131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y35961 : List ℕ := [524287, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c35961 : search [(x36238, y36238, 1209631)] 1000 x35961 y35961 524281 (opens x35961) (succProd x35961) x35961.prod (cands x35961 524281) = true := by decide +kernel
theorem d35961 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x35961 y35961 524281 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d36238 C) _ _ _ _ (by norm_num) c35961

def x29082 : List ℕ := [131071, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y29082 : List ℕ := [262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c29082 : search [(x29624, y29624, 33554365), (x30492, y30492, 16775137), (x31068, y31068, 1048573), (x35961, y35961, 524281)] 1000 x29082 y29082 262141 (opens x29082) (succProd x29082) x29082.prod (cands x29082 262141) = true := by decide +kernel
theorem d29082 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29082 y29082 262141 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d29624 C
    · exact d30492 C
    · exact d31068 C
    · exact d35961 C) _ _ _ _ (by norm_num) c29082

def x37260 : List ℕ := [262111, 210943, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y37260 : List ℕ := [504991, 131071, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c37260 : search [] 1000 x37260 y37260 524221 (opens x37260) (succProd x37260) x37260.prod (cands x37260 524221) = true := by decide +kernel
theorem d37260 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x37260 y37260 524221 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c37260

def x37224 : List ℕ := [210943, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y37224 : List ℕ := [131071, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c37224 : search [(x37260, y37260, 524221)] 1000 x37224 y37224 210943 (opens x37224) (succProd x37224) x37224.prod (cands x37224 210943) = true := by decide +kernel
theorem d37224 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x37224 y37224 210943 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d37260 C) _ _ _ _ (by norm_num) c37224

def x38384 : List ℕ := [262111, 37591, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y38384 : List ℕ := [210943, 131071, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c38384 : search [] 1000 x38384 y38384 262111 (opens x38384) (succProd x38384) x38384.prod (cands x38384 262111) = true := by decide +kernel
theorem d38384 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x38384 y38384 262111 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c38384

def x40442 : List ℕ := [131071, 8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y40442 : List ℕ := [121951, 108631, 37591, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c40442 : search [] 1000 x40442 y40442 131071 (opens x40442) (succProd x40442) x40442.prod (cands x40442 131071) = true := by decide +kernel
theorem d40442 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x40442 y40442 131071 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c40442

def x39988 : List ℕ := [8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y39988 : List ℕ := [108631, 37591, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c39988 : search [(x40442, y40442, 131071)] 1000 x39988 y39988 65521 (opens x39988) (succProd x39988) x39988.prod (cands x39988 65521) = true := by decide +kernel
theorem d39988 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x39988 y39988 65521 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d40442 C) _ _ _ _ (by norm_num) c39988

def x29072 : List ℕ := [8191, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y29072 : List ℕ := [26161, 24571, 16381, 13183, 11743, 9397, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c29072 : search [(x29082, y29082, 262141), (x37224, y37224, 210943), (x38384, y38384, 262111), (x39988, y39988, 65521)] 1000 x29072 y29072 32761 (opens x29072) (succProd x29072) x29072.prod (cands x29072 32761) = true := by decide +kernel
theorem d29072 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29072 y29072 32761 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d29082 C
    · exact d37224 C
    · exact d38384 C
    · exact d39988 C) _ _ _ _ (by norm_num) c29072

def x41631 : List ℕ := [786271, 524287, 131071, 24571, 9397, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y41631 : List ℕ := [566911, 504991, 210943, 49141, 18793, 13183, 11743, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c41631 : search [] 1000 x41631 y41631 786271 (opens x41631) (succProd x41631) x41631.prod (cands x41631 786271) = true := by decide +kernel
theorem d41631 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41631 y41631 786271 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c41631

def x41379 : List ℕ := [131071, 24571, 9397, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y41379 : List ℕ := [210943, 49141, 18793, 13183, 11743, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c41379 : search [(x41631, y41631, 786271)] 1000 x41379 y41379 262141 (opens x41379) (succProd x41379) x41379.prod (cands x41379 262141) = true := by decide +kernel
theorem d41379 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41379 y41379 262141 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d41631 C) _ _ _ _ (by norm_num) c41379

def x43377 : List ℕ := [1572511, 210943, 131071, 49141, 24571, 11743, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y43377 : List ℕ := [33292033, 16158367, 11184127, 4194271, 699007, 524287, 404113, 121951, 37591, 26161, 13183, 9397, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c43377 : search [] 1000 x43377 y43377 50320321 (opens x43377) (succProd x43377) x43377.prod (cands x43377 50320321) = true := by decide +kernel
theorem d43377 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x43377 y43377 50320321 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c43377

def x44932 : List ℕ := [67108351, 50320351, 22368223, 2419057, 1572511, 1048573, 699007, 524287, 131071, 49141, 24571, 11743, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y44932 : List ℕ := [4194271, 566911, 404113, 210943, 121951, 37591, 26161, 13183, 9397, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c44932 : search [] 1000 x44932 y44932 268433401 (opens x44932) (succProd x44932) x44932.prod (cands x44932 268433401) = true := by decide +kernel
theorem d44932 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x44932 y44932 268433401 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c44932

def x44917 : List ℕ := [524287, 131071, 49141, 24571, 11743, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y44917 : List ℕ := [566911, 404113, 210943, 121951, 37591, 26161, 13183, 9397, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c44917 : search [(x44932, y44932, 268433401)] 1000 x44917 y44917 524287 (opens x44917) (succProd x44917) x44917.prod (cands x44917 524287) = true := by decide +kernel
theorem d44917 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x44917 y44917 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d44932 C) _ _ _ _ (by norm_num) c44917

def x44370 : List ℕ := [131071, 49141, 24571, 11743, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y44370 : List ℕ := [210943, 121951, 37591, 26161, 13183, 9397, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c44370 : search [(x44917, y44917, 524287)] 1000 x44370 y44370 262141 (opens x44370) (succProd x44370) x44370.prod (cands x44370 262141) = true := by decide +kernel
theorem d44370 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x44370 y44370 262141 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d44917 C) _ _ _ _ (by norm_num) c44370

def x43223 : List ℕ := [49141, 24571, 11743, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y43223 : List ℕ := [121951, 37591, 26161, 13183, 9397, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c43223 : search [(x43377, y43377, 50320321), (x44370, y44370, 262141)] 1000 x43223 y43223 98281 (opens x43223) (succProd x43223) x43223.prod (cands x43223 98281) = true := by decide +kernel
theorem d43223 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x43223 y43223 98281 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d43377 C
    · exact d44370 C) _ _ _ _ (by norm_num) c43223

def x42900 : List ℕ := [24571, 11743, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y42900 : List ℕ := [26161, 13183, 9397, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c42900 : search [(x43223, y43223, 98281)] 1000 x42900 y42900 24571 (opens x42900) (succProd x42900) x42900.prod (cands x42900 24571) = true := by decide +kernel
theorem d42900 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x42900 y42900 24571 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d43223 C) _ _ _ _ (by norm_num) c42900

def x46864 : List ℕ := [37591, 24571, 13183, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y46864 : List ℕ := [49141, 11743, 9397, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c46864 : search [] 1000 x46864 y46864 75181 (opens x46864) (succProd x46864) x46864.prod (cands x46864 75181) = true := by decide +kernel
theorem d46864 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x46864 y46864 75181 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c46864

def x47489 : List ℕ := [24571, 13183, 6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y47489 : List ℕ := [37591, 11743, 9397, 8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c47489 : search [] 1000 x47489 y47489 49141 (opens x47489) (succProd x47489) x47489.prod (cands x47489 49141) = true := by decide +kernel
theorem d47489 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x47489 y47489 49141 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c47489

def x41362 : List ℕ := [6143, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y41362 : List ℕ := [8191, 7621, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c41362 : search [(x41379, y41379, 262141), (x42900, y42900, 24571), (x46864, y46864, 75181), (x47489, y47489, 49141)] 1000 x41362 y41362 6143 (opens x41362) (succProd x41362) x41362.prod (cands x41362 6143) = true := by decide +kernel
theorem d41362 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41362 y41362 6143 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d41379 C
    · exact d42900 C
    · exact d46864 C
    · exact d47489 C) _ _ _ _ (by norm_num) c41362

def x48699 : List ℕ := [131071, 113647, 26161, 8191, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y48699 : List ℕ := [262111, 52321, 28411, 16381, 13183, 11743, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c48699 : search [] 1000 x48699 y48699 262141 (opens x48699) (succProd x48699) x48699.prod (cands x48699 262141) = true := by decide +kernel
theorem d48699 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48699 y48699 262141 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c48699

def x48415 : List ℕ := [26161, 8191, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y48415 : List ℕ := [28411, 16381, 13183, 11743, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c48415 : search [(x48699, y48699, 262141)] 1000 x48415 y48415 52321 (opens x48415) (succProd x48415) x48415.prod (cands x48415 52321) = true := by decide +kernel
theorem d48415 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48415 y48415 52321 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d48699 C) _ _ _ _ (by norm_num) c48415

def x51097 : List ℕ := [524287, 56821, 28411, 8191, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y51097 : List ℕ := [504991, 372871, 262111, 210943, 131071, 26161, 16381, 13183, 11743, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c51097 : search [] 1000 x51097 y51097 524287 (opens x51097) (succProd x51097) x51097.prod (cands x51097 524287) = true := by decide +kernel
theorem d51097 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51097 y51097 524287 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c51097

def x50490 : List ℕ := [56821, 28411, 8191, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y50490 : List ℕ := [262111, 210943, 131071, 26161, 16381, 13183, 11743, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c50490 : search [(x51097, y51097, 524287)] 1000 x50490 y50490 227281 (opens x50490) (succProd x50490) x50490.prod (cands x50490 227281) = true := by decide +kernel
theorem d50490 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x50490 y50490 227281 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d51097 C) _ _ _ _ (by norm_num) c50490

def x49725 : List ℕ := [56821, 28411, 8191, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y49725 : List ℕ := [131071, 26161, 16381, 13183, 11743, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c49725 : search [(x50490, y50490, 227281)] 1000 x49725 y49725 113641 (opens x49725) (succProd x49725) x49725.prod (cands x49725 113641) = true := by decide +kernel
theorem d49725 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x49725 y49725 113641 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d50490 C) _ _ _ _ (by norm_num) c49725

def x51745 : List ℕ := [262111, 210943, 131071, 28411, 8191, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y51745 : List ℕ := [56821, 26161, 16381, 13183, 11743, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c51745 : search [] 1000 x51745 y51745 262111 (opens x51745) (succProd x51745) x51745.prod (cands x51745 262111) = true := by decide +kernel
theorem d51745 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51745 y51745 262111 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c51745

def x52920 : List ℕ := [262111, 131071, 28411, 8191, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y52920 : List ℕ := [210943, 56821, 26161, 16381, 13183, 11743, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c52920 : search [] 1000 x52920 y52920 262111 (opens x52920) (succProd x52920) x52920.prod (cands x52920 262111) = true := by decide +kernel
theorem d52920 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x52920 y52920 262111 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c52920

def x51743 : List ℕ := [131071, 28411, 8191, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y51743 : List ℕ := [56821, 26161, 16381, 13183, 11743, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c51743 : search [(x51745, y51745, 262111), (x52920, y52920, 262111)] 1000 x51743 y51743 131071 (opens x51743) (succProd x51743) x51743.prod (cands x51743 131071) = true := by decide +kernel
theorem d51743 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51743 y51743 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d51745 C
    · exact d52920 C) _ _ _ _ (by norm_num) c51743

def x54140 : List ℕ := [28411, 8191, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y54140 : List ℕ := [131071, 56821, 26161, 16381, 13183, 11743, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c54140 : search [] 1000 x54140 y54140 113641 (opens x54140) (succProd x54140) x54140.prod (cands x54140 113641) = true := by decide +kernel
theorem d54140 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x54140 y54140 113641 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c54140

def x55350 : List ℕ := [11743, 7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y55350 : List ℕ := [8191, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c55350 : search [] 1000 x55350 y55350 11743 (opens x55350) (succProd x55350) x55350.prod (cands x55350 11743) = true := by decide +kernel
theorem d55350 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x55350 y55350 11743 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c55350

def x48403 : List ℕ := [7103, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y48403 : List ℕ := [6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c48403 : search [(x48415, y48415, 52321), (x49725, y49725, 113641), (x51743, y51743, 131071), (x54140, y54140, 113641), (x55350, y55350, 11743)] 1000 x48403 y48403 7103 (opens x48403) (succProd x48403) x48403.prod (cands x48403 7103) = true := by decide +kernel
theorem d48403 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48403 y48403 7103 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d48415 C
    · exact d49725 C
    · exact d51743 C
    · exact d54140 C
    · exact d55350 C) _ _ _ _ (by norm_num) c48403

def x56311 : List ℕ := [524287, 15241, 8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y56311 : List ℕ := [786431, 780287, 757487, 731567, 699007, 528383, 504991, 372871, 262127, 262111, 196583, 195071, 131071, 131063, 66047, 48767, 33023, 16381, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c56311 : search [] 1000 x56311 y56311 524287 (opens x56311) (succProd x56311) x56311.prod (cands x56311 524287) = true := by decide +kernel
theorem d56311 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56311 y56311 524287 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c56311

def x56163 : List ℕ := [15241, 8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y56163 : List ℕ := [262127, 262111, 196583, 195071, 131071, 131063, 66047, 48767, 33023, 16381, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c56163 : search [(x56311, y56311, 524287)] 1000 x56163 y56163 243841 (opens x56163) (succProd x56163) x56163.prod (cands x56163 243841) = true := by decide +kernel
theorem d56163 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56163 y56163 243841 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d56311 C) _ _ _ _ (by norm_num) c56163

def x59195 : List ℕ := [131071, 16381, 8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y59195 : List ℕ := [36070961, 33548287, 33292033, 32319487, 31459487, 23411711, 16781441, 16776191, 12482321, 11184127, 8454143, 6059903, 5852927, 4226297, 4194271, 3901951, 2097023, 2019967, 786431, 780287, 757487, 699007, 528383, 524287, 504991, 393143, 372871, 262127, 243871, 195071, 131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c59195 : search [] 1000 x59195 y59195 33553921 (opens x59195) (succProd x59195) x59195.prod (cands x59195 33553921) = true := by decide +kernel
theorem d59195 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59195 y59195 33553921 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c59195

def x58605 : List ℕ := [131071, 16381, 8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y58605 : List ℕ := [33292033, 32319487, 31459487, 23411711, 16781441, 16776191, 12482321, 11184127, 8454143, 6059903, 5852927, 4226297, 4194271, 3901951, 2097023, 2019967, 786431, 780287, 757487, 699007, 528383, 524287, 504991, 393143, 372871, 262127, 243871, 195071, 131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c58605 : search [(x59195, y59195, 33553921)] 1000 x58605 y58605 16776961 (opens x58605) (succProd x58605) x58605.prod (cands x58605 16776961) = true := by decide +kernel
theorem d58605 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x58605 y58605 16776961 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d59195 C) _ _ _ _ (by norm_num) c58605

def x58010 : List ℕ := [131071, 16381, 8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y58010 : List ℕ := [23411711, 16781441, 16776191, 12482321, 11184127, 8454143, 6059903, 5852927, 4226297, 4194271, 3901951, 2097023, 2019967, 786431, 780287, 757487, 699007, 528383, 524287, 504991, 393143, 372871, 262127, 243871, 195071, 131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c58010 : search [(x58605, y58605, 16776961)] 1000 x58010 y58010 16776961 (opens x58010) (succProd x58010) x58010.prod (cands x58010 16776961) = true := by decide +kernel
theorem d58010 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x58010 y58010 16776961 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d58605 C) _ _ _ _ (by norm_num) c58010

def x60910 : List ℕ := [524287, 243871, 16381, 8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y60910 : List ℕ := [757487, 699007, 528383, 504991, 487741, 393143, 372871, 262127, 195071, 131071, 131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c60910 : search [] 1000 x60910 y60910 524287 (opens x60910) (succProd x60910) x60910.prod (cands x60910 524287) = true := by decide +kernel
theorem d60910 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x60910 y60910 524287 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c60910

def x60198 : List ℕ := [243871, 16381, 8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y60198 : List ℕ := [393143, 372871, 262127, 195071, 131071, 131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c60198 : search [(x60910, y60910, 524287)] 1000 x60198 y60198 487741 (opens x60198) (succProd x60198) x60198.prod (cands x60198 487741) = true := by decide +kernel
theorem d60198 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x60198 y60198 487741 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d60910 C) _ _ _ _ (by norm_num) c60198

def x61681 : List ℕ := [16381, 8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y61681 : List ℕ := [262127, 243871, 195071, 131071, 131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c61681 : search [] 1000 x61681 y61681 262081 (opens x61681) (succProd x61681) x61681.prod (cands x61681 262081) = true := by decide +kernel
theorem d61681 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x61681 y61681 262081 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c61681

def x57787 : List ℕ := [16381, 8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y57787 : List ℕ := [131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c57787 : search [(x58010, y58010, 16776961), (x60198, y60198, 487741), (x61681, y61681, 262081)] 1000 x57787 y57787 131041 (opens x57787) (succProd x57787) x57787.prod (cands x57787 131041) = true := by decide +kernel
theorem d57787 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x57787 y57787 131041 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d58010 C
    · exact d60198 C
    · exact d61681 C) _ _ _ _ (by norm_num) c57787

def x62704 : List ℕ := [8191, 7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y62704 : List ℕ := [16381, 15241, 11743, 8807, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c62704 : search [] 1000 x62704 y62704 32761 (opens x62704) (succProd x62704) x62704.prod (cands x62704 32761) = true := by decide +kernel
theorem d62704 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x62704 y62704 32761 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c62704

def x63354 : List ℕ := [7621, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y63354 : List ℕ := [8191, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c63354 : search [] 1000 x63354 y63354 7621 (opens x63354) (succProd x63354) x63354.prod (cands x63354 7621) = true := by decide +kernel
theorem d63354 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x63354 y63354 7621 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c63354

def x64697 : List ℕ := [524287, 131071, 13183, 8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y64697 : List ℕ := [3348481, 1048573, 1048447, 699007, 404113, 262111, 37591, 35227, 16381, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c64697 : search [] 1000 x64697 y64697 2097145 (opens x64697) (succProd x64697) x64697.prod (cands x64697 2097145) = true := by decide +kernel
theorem d64697 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x64697 y64697 2097145 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c64697

def x64119 : List ℕ := [524287, 131071, 13183, 8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y64119 : List ℕ := [699007, 404113, 262111, 37591, 35227, 16381, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c64119 : search [(x64697, y64697, 2097145)] 1000 x64119 y64119 524287 (opens x64119) (succProd x64119) x64119.prod (cands x64119 524287) = true := by decide +kernel
theorem d64119 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x64119 y64119 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d64697 C) _ _ _ _ (by norm_num) c64119

def x65317 : List ℕ := [131071, 13183, 8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y65317 : List ℕ := [524287, 404113, 262111, 37591, 35227, 16381, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c65317 : search [] 1000 x65317 y65317 524281 (opens x65317) (succProd x65317) x65317.prod (cands x65317 524281) = true := by decide +kernel
theorem d65317 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x65317 y65317 524281 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c65317

def x64068 : List ℕ := [13183, 8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y64068 : List ℕ := [37591, 35227, 16381, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c64068 : search [(x64119, y64119, 524287), (x65317, y65317, 524281)] 1000 x64068 y64068 105457 (opens x64068) (succProd x64068) x64068.prod (cands x64068 105457) = true := by decide +kernel
theorem d64068 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x64068 y64068 105457 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d64119 C
    · exact d65317 C) _ _ _ _ (by norm_num) c64068

def x67645 : List ℕ := [1048447, 524287, 210943, 131071, 75181, 37591, 35227, 8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y67645 : List ℕ := [262111, 26161, 16381, 13183, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c67645 : search [] 1000 x67645 y67645 1048447 (opens x67645) (succProd x67645) x67645.prod (cands x67645 1048447) = true := by decide +kernel
theorem d67645 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67645 y67645 1048447 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c67645

def x67239 : List ℕ := [210943, 131071, 75181, 37591, 35227, 8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y67239 : List ℕ := [26161, 16381, 13183, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c67239 : search [(x67645, y67645, 1048447)] 1000 x67239 y67239 210943 (opens x67239) (succProd x67239) x67239.prod (cands x67239 210943) = true := by decide +kernel
theorem d67239 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67239 y67239 210943 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d67645 C) _ _ _ _ (by norm_num) c67239

def x68455 : List ℕ := [524287, 524221, 262111, 131071, 75181, 37591, 35227, 8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y68455 : List ℕ := [210943, 26161, 16381, 13183, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c68455 : search [] 1000 x68455 y68455 524287 (opens x68455) (succProd x68455) x68455.prod (cands x68455 524287) = true := by decide +kernel
theorem d68455 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x68455 y68455 524287 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c68455

def x68451 : List ℕ := [131071, 75181, 37591, 35227, 8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y68451 : List ℕ := [210943, 26161, 16381, 13183, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c68451 : search [(x68455, y68455, 524287)] 1000 x68451 y68451 131071 (opens x68451) (succProd x68451) x68451.prod (cands x68451 131071) = true := by decide +kernel
theorem d68451 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x68451 y68451 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d68455 C) _ _ _ _ (by norm_num) c68451

def x67235 : List ℕ := [37591, 35227, 8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y67235 : List ℕ := [26161, 16381, 13183, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c67235 : search [(x67239, y67239, 210943), (x68451, y68451, 131071)] 1000 x67235 y67235 37591 (opens x67235) (succProd x67235) x67235.prod (cands x67235 37591) = true := by decide +kernel
theorem d67235 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67235 y67235 37591 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d67239 C
    · exact d68451 C) _ _ _ _ (by norm_num) c67235

def x66830 : List ℕ := [8807, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y66830 : List ℕ := [16381, 13183, 9397, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c66830 : search [(x67235, y67235, 37591)] 1000 x66830 y66830 17613 (opens x66830) (succProd x66830) x66830.prod (cands x66830 17613) = true := by decide +kernel
theorem d66830 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x66830 y66830 17613 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d67235 C) _ _ _ _ (by norm_num) c66830

def x71388 : List ℕ := [131071, 11743, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y71388 : List ℕ := [3401471, 2419057, 1935781, 1048447, 786431, 566911, 563663, 528383, 524287, 262111, 225527, 210943, 196583, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c71388 : search [] 1000 x71388 y71388 4194241 (opens x71388) (succProd x71388) x71388.prod (cands x71388 4194241) = true := by decide +kernel
theorem d71388 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x71388 y71388 4194241 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c71388

def x70644 : List ℕ := [131071, 11743, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y70644 : List ℕ := [1048447, 786431, 566911, 563663, 528383, 524287, 262111, 225527, 210943, 196583, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c70644 : search [(x71388, y71388, 4194241)] 1000 x70644 y70644 1048561 (opens x70644) (succProd x70644) x70644.prod (cands x70644 1048561) = true := by decide +kernel
theorem d70644 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x70644 y70644 1048561 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d71388 C) _ _ _ _ (by norm_num) c70644

def x72204 : List ℕ := [524287, 210943, 11743, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y72204 : List ℕ := [563663, 528383, 262111, 225527, 196583, 131071, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c72204 : search [] 1000 x72204 y72204 524287 (opens x72204) (succProd x72204) x72204.prod (cands x72204 524287) = true := by decide +kernel
theorem d72204 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x72204 y72204 524287 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c72204

def x73744 : List ℕ := [262111, 11743, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y73744 : List ℕ := [524221, 225527, 210943, 196583, 131071, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c73744 : search [] 1000 x73744 y73744 524221 (opens x73744) (succProd x73744) x73744.prod (cands x73744 524221) = true := by decide +kernel
theorem d73744 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x73744 y73744 524221 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c73744

def x74297 : List ℕ := [524287, 11743, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y74297 : List ℕ := [262111, 225527, 210943, 196583, 131071, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c74297 : search [] 1000 x74297 y74297 524287 (opens x74297) (succProd x74297) x74297.prod (cands x74297 524287) = true := by decide +kernel
theorem d74297 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x74297 y74297 524287 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c74297

def x73228 : List ℕ := [11743, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y73228 : List ℕ := [225527, 210943, 196583, 131071, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c73228 : search [(x73744, y73744, 524221), (x74297, y74297, 524287)] 1000 x73228 y73228 187873 (opens x73228) (succProd x73228) x73228.prod (cands x73228 187873) = true := by decide +kernel
theorem d73228 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x73228 y73228 187873 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d73744 C
    · exact d74297 C) _ _ _ _ (by norm_num) c73228

def x71944 : List ℕ := [11743, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y71944 : List ℕ := [131071, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c71944 : search [(x72204, y72204, 524287), (x73228, y73228, 187873)] 1000 x71944 y71944 187873 (opens x71944) (succProd x71944) x71944.prod (cands x71944 187873) = true := by decide +kernel
theorem d71944 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x71944 y71944 187873 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d72204 C
    · exact d73228 C) _ _ _ _ (by norm_num) c71944

def x76423 : List ℕ := [504991, 262111, 131071, 13183, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y76423 : List ℕ := [316391, 225527, 196583, 66047, 33023, 18793, 16381, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c76423 : search [] 1000 x76423 y76423 504991 (opens x76423) (succProd x76423) x76423.prod (cands x76423 504991) = true := by decide +kernel
theorem d76423 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x76423 y76423 504991 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c76423

def x77509 : List ℕ := [524287, 524221, 262111, 131071, 13183, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y77509 : List ℕ := [757487, 528383, 504991, 316391, 225527, 196583, 66047, 33023, 18793, 16381, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c77509 : search [] 1000 x77509 y77509 524287 (opens x77509) (succProd x77509) x77509.prod (cands x77509 524287) = true := by decide +kernel
theorem d77509 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x77509 y77509 524287 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c77509

def x77081 : List ℕ := [524221, 262111, 131071, 13183, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y77081 : List ℕ := [504991, 316391, 225527, 196583, 66047, 33023, 18793, 16381, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c77081 : search [(x77509, y77509, 524287)] 1000 x77081 y77081 524221 (opens x77081) (succProd x77081) x77081.prod (cands x77081 524221) = true := by decide +kernel
theorem d77081 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x77081 y77081 524221 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d77509 C) _ _ _ _ (by norm_num) c77081

def x75968 : List ℕ := [262111, 131071, 13183, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y75968 : List ℕ := [225527, 196583, 66047, 33023, 18793, 16381, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c75968 : search [(x76423, y76423, 504991), (x77081, y77081, 524221)] 1000 x75968 y75968 262111 (opens x75968) (succProd x75968) x75968.prod (cands x75968 262111) = true := by decide +kernel
theorem d75968 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x75968 y75968 262111 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d76423 C
    · exact d77081 C) _ _ _ _ (by norm_num) c75968

def x79255 : List ℕ := [131071, 13183, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y79255 : List ℕ := [316391, 262111, 225527, 196583, 66047, 33023, 18793, 16381, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c79255 : search [] 1000 x79255 y79255 262141 (opens x79255) (succProd x79255) x79255.prod (cands x79255 262141) = true := by decide +kernel
theorem d79255 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x79255 y79255 262141 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c79255

def x75588 : List ℕ := [131071, 13183, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y75588 : List ℕ := [196583, 66047, 33023, 18793, 16381, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c75588 : search [(x75968, y75968, 262111), (x79255, y79255, 262141)] 1000 x75588 y75588 131071 (opens x75588) (succProd x75588) x75588.prod (cands x75588 131071) = true := by decide +kernel
theorem d75588 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x75588 y75588 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d75968 C
    · exact d79255 C) _ _ _ _ (by norm_num) c75588

def x79856 : List ℕ := [13183, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y79856 : List ℕ := [196583, 131071, 66047, 33023, 18793, 16381, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c79856 : search [] 1000 x79856 y79856 210913 (opens x79856) (succProd x79856) x79856.prod (cands x79856 210913) = true := by decide +kernel
theorem d79856 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x79856 y79856 210913 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c79856

def x80822 : List ℕ := [16381, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y80822 : List ℕ := [53147, 39551, 33023, 26573, 18793, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c80822 : search [] 1000 x80822 y80822 65521 (opens x80822) (succProd x80822) x80822.prod (cands x80822 65521) = true := by decide +kernel
theorem d80822 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x80822 y80822 65521 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c80822

def x81492 : List ℕ := [2113471, 524287, 131071, 33023, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y81492 : List ℕ := [16907767, 16777183, 6749383, 4194271, 1209631, 1048573, 1048447, 262111, 210943, 150343, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c81492 : search [] 1000 x81492 y81492 33815521 (opens x81492) (succProd x81492) x81492.prod (cands x81492 33815521) = true := by decide +kernel
theorem d81492 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x81492 y81492 33815521 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c81492

def x83120 : List ℕ := [524287, 150343, 33023, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y83120 : List ℕ := [1048573, 1048447, 262111, 210943, 131071, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c83120 : search [] 1000 x83120 y83120 1048573 (opens x83120) (succProd x83120) x83120.prod (cands x83120 1048573) = true := by decide +kernel
theorem d83120 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x83120 y83120 1048573 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c83120

def x82807 : List ℕ := [150343, 33023, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y82807 : List ℕ := [262111, 210943, 131071, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c82807 : search [(x83120, y83120, 1048573)] 1000 x82807 y82807 300685 (opens x82807) (succProd x82807) x82807.prod (cands x82807 300685) = true := by decide +kernel
theorem d82807 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x82807 y82807 300685 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d83120 C) _ _ _ _ (by norm_num) c82807

def x81461 : List ℕ := [33023, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y81461 : List ℕ := [26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c81461 : search [(x81492, y81492, 33815521), (x82807, y82807, 300685)] 1000 x81461 y81461 66045 (opens x81461) (succProd x81461) x81461.prod (cands x81461 66045) = true := by decide +kernel
theorem d81461 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x81461 y81461 66045 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d81492 C
    · exact d82807 C) _ _ _ _ (by norm_num) c81461

def x84449 : List ℕ := [39551, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y84449 : List ℕ := [33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c84449 : search [] 1000 x84449 y84449 79101 (opens x84449) (succProd x84449) x84449.prod (cands x84449 79101) = true := by decide +kernel
theorem d84449 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x84449 y84449 79101 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c84449

def x85526 : List ℕ := [150343, 131071, 53147, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y85526 : List ℕ := [212587, 39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c85526 : search [] 1000 x85526 y85526 150343 (opens x85526) (succProd x85526) x85526.prod (cands x85526 150343) = true := by decide +kernel
theorem d85526 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x85526 y85526 150343 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c85526

def x85383 : List ℕ := [53147, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y85383 : List ℕ := [39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c85383 : search [(x85526, y85526, 150343)] 1000 x85383 y85383 106293 (opens x85383) (succProd x85383) x85383.prod (cands x85383 106293) = true := by decide +kernel
theorem d85383 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x85383 y85383 106293 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d85526 C) _ _ _ _ (by norm_num) c85383

def x86717 : List ℕ := [150343, 131071, 66047, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y86717 : List ℕ := [53147, 39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c86717 : search [] 1000 x86717 y86717 150343 (opens x86717) (succProd x86717) x86717.prod (cands x86717 150343) = true := by decide +kernel
theorem d86717 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x86717 y86717 150343 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c86717

def x87852 : List ℕ := [79103, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y87852 : List ℕ := [66047, 53147, 39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c87852 : search [] 1000 x87852 y87852 79103 (opens x87852) (succProd x87852) x87852.prod (cands x87852 79103) = true := by decide +kernel
theorem d87852 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x87852 y87852 79103 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c87852

def x88939 : List ℕ := [210943, 150343, 131071, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y88939 : List ℕ := [196583, 112757, 79103, 66047, 53147, 39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c88939 : search [] 1000 x88939 y88939 210943 (opens x88939) (succProd x88939) x88939.prod (cands x88939 210943) = true := by decide +kernel
theorem d88939 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x88939 y88939 210943 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c88939

def x88838 : List ℕ := [150343, 131071, 18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y88838 : List ℕ := [112757, 79103, 66047, 53147, 39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c88838 : search [(x88939, y88939, 210943)] 1000 x88838 y88838 150343 (opens x88838) (succProd x88838) x88838.prod (cands x88838 150343) = true := by decide +kernel
theorem d88838 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x88838 y88838 150343 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d88939 C) _ _ _ _ (by norm_num) c88838

def x88836 : List ℕ := [18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y88836 : List ℕ := [112757, 79103, 66047, 53147, 39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c88836 : search [(x88838, y88838, 150343)] 1000 x88836 y88836 75169 (opens x88836) (succProd x88836) x88836.prod (cands x88836 75169) = true := by decide +kernel
theorem d88836 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x88836 y88836 75169 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d88838 C) _ _ _ _ (by norm_num) c88836

def x86714 : List ℕ := [18793, 9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y86714 : List ℕ := [53147, 39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c86714 : search [(x86717, y86717, 150343), (x87852, y87852, 79103), (x88836, y88836, 75169)] 1000 x86714 y86714 37585 (opens x86714) (succProd x86714) x86714.prod (cands x86714 37585) = true := by decide +kernel
theorem d86714 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x86714 y86714 37585 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d86717 C
    · exact d87852 C
    · exact d88836 C) _ _ _ _ (by norm_num) c86714

def x80414 : List ℕ := [9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y80414 : List ℕ := [13183, 11743, 9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c80414 : search [(x80822, y80822, 65521), (x81461, y81461, 66045), (x84449, y84449, 79101), (x85383, y85383, 106293), (x86714, y86714, 37585)] 1000 x80414 y80414 9397 (opens x80414) (succProd x80414) x80414.prod (cands x80414 9397) = true := by decide +kernel
theorem d80414 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x80414 y80414 9397 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d80822 C
    · exact d81461 C
    · exact d84449 C
    · exact d85383 C
    · exact d86714 C) _ _ _ _ (by norm_num) c80414

def x70596 : List ℕ := [9397, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y70596 : List ℕ := [9887, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c70596 : search [(x70644, y70644, 1048561), (x71944, y71944, 187873), (x75588, y75588, 131071), (x79856, y79856, 210913), (x80414, y80414, 9397)] 1000 x70596 y70596 9397 (opens x70596) (succProd x70596) x70596.prod (cands x70596 9397) = true := by decide +kernel
theorem d70596 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x70596 y70596 9397 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d70644 C
    · exact d71944 C
    · exact d75588 C
    · exact d79856 C
    · exact d80414 C) _ _ _ _ (by norm_num) c70596

def x91539 : List ℕ := [4194271, 524287, 262111, 131071, 11743, 9887, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y91539 : List ℕ := [16158367, 11184127, 10124287, 1700563, 1048573, 699007, 524221, 404113, 37591, 16381, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c91539 : search [] 1000 x91539 y91539 16777081 (opens x91539) (succProd x91539) x91539.prod (cands x91539 16777081) = true := by decide +kernel
theorem d91539 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x91539 y91539 16777081 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c91539

def x91366 : List ℕ := [524287, 262111, 131071, 11743, 9887, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y91366 : List ℕ := [1700563, 1048573, 699007, 524221, 404113, 37591, 16381, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c91366 : search [(x91539, y91539, 16777081)] 1000 x91366 y91366 2097145 (opens x91366) (succProd x91366) x91366.prod (cands x91366 2097145) = true := by decide +kernel
theorem d91366 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x91366 y91366 2097145 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d91539 C) _ _ _ _ (by norm_num) c91366

def x92777 : List ℕ := [131071, 11743, 9887, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y92777 : List ℕ := [262111, 37591, 16381, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c92777 : search [] 1000 x92777 y92777 262141 (opens x92777) (succProd x92777) x92777.prod (cands x92777 262141) = true := by decide +kernel
theorem d92777 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x92777 y92777 262141 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c92777

def x91028 : List ℕ := [11743, 9887, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y91028 : List ℕ := [37591, 16381, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c91028 : search [(x91366, y91366, 2097145), (x92777, y92777, 262141)] 1000 x91028 y91028 93937 (opens x91028) (succProd x91028) x91028.prod (cands x91028 93937) = true := by decide +kernel
theorem d91028 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x91028 y91028 93937 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d91366 C
    · exact d92777 C) _ _ _ _ (by norm_num) c91028

def x93639 : List ℕ := [524287, 131071, 37591, 16381, 9887, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y93639 : List ℕ := [504991, 75181, 11743, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c93639 : search [] 1000 x93639 y93639 1048573 (opens x93639) (succProd x93639) x93639.prod (cands x93639 1048573) = true := by decide +kernel
theorem d93639 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x93639 y93639 1048573 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c93639

def x94498 : List ℕ := [131071, 33023, 13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y94498 : List ℕ := [524287, 262111, 37591, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c94498 : search [] 1000 x94498 y94498 524281 (opens x94498) (succProd x94498) x94498.prod (cands x94498 524281) = true := by decide +kernel
theorem d94498 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x94498 y94498 524281 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c94498

def x95173 : List ℕ := [33023, 13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y95173 : List ℕ := [131071, 37591, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c95173 : search [] 1000 x95173 y95173 132089 (opens x95173) (succProd x95173) x95173.prod (cands x95173 132089) = true := by decide +kernel
theorem d95173 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x95173 y95173 132089 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c95173

def x96752 : List ℕ := [786431, 524287, 131071, 37591, 13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y96752 : List ℕ := [563663, 528383, 316391, 262111, 196583, 75181, 70457, 66047, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c96752 : search [] 1000 x96752 y96752 786431 (opens x96752) (succProd x96752) x96752.prod (cands x96752 786431) = true := by decide +kernel
theorem d96752 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x96752 y96752 786431 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c96752

def x97339 : List ℕ := [2096893, 1048573, 1048447, 524287, 131071, 37591, 13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y97339 : List ℕ := [3401213, 786431, 563663, 528383, 316391, 262111, 196583, 75181, 70457, 66047, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c97339 : search [] 1000 x97339 y97339 4193785 (opens x97339) (succProd x97339) x97339.prod (cands x97339 4193785) = true := by decide +kernel
theorem d97339 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x97339 y97339 4193785 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c97339

def x98661 : List ℕ := [1048447, 524287, 131071, 37591, 13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y98661 : List ℕ := [1048573, 786431, 563663, 528383, 316391, 262111, 196583, 75181, 70457, 66047, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c98661 : search [] 1000 x98661 y98661 2096893 (opens x98661) (succProd x98661) x98661.prod (cands x98661 2096893) = true := by decide +kernel
theorem d98661 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x98661 y98661 2096893 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c98661

def x97317 : List ℕ := [524287, 131071, 37591, 13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y97317 : List ℕ := [786431, 563663, 528383, 316391, 262111, 196583, 75181, 70457, 66047, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c97317 : search [(x97339, y97339, 4193785), (x98661, y98661, 2096893)] 1000 x97317 y97317 524287 (opens x97317) (succProd x97317) x97317.prod (cands x97317 524287) = true := by decide +kernel
theorem d97317 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x97317 y97317 524287 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d97339 C
    · exact d98661 C) _ _ _ _ (by norm_num) c97317

def x96202 : List ℕ := [131071, 37591, 13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y96202 : List ℕ := [316391, 262111, 196583, 75181, 70457, 66047, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c96202 : search [(x96752, y96752, 786431), (x97317, y97317, 524287)] 1000 x96202 y96202 524281 (opens x96202) (succProd x96202) x96202.prod (cands x96202 524281) = true := by decide +kernel
theorem d96202 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x96202 y96202 524281 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d96752 C
    · exact d97317 C) _ _ _ _ (by norm_num) c96202

def x95817 : List ℕ := [37591, 13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y95817 : List ℕ := [75181, 70457, 66047, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c95817 : search [(x96202, y96202, 524281)] 1000 x95817 y95817 75181 (opens x95817) (succProd x95817) x95817.prod (cands x95817 75181) = true := by decide +kernel
theorem d95817 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x95817 y95817 75181 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d96202 C) _ _ _ _ (by norm_num) c95817

def x101770 : List ℕ := [13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y101770 : List ℕ := [131063, 76367, 70457, 66047, 48767, 38183, 37591, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c101770 : search [] 1000 x101770 y101770 105457 (opens x101770) (succProd x101770) x101770.prod (cands x101770 105457) = true := by decide +kernel
theorem d101770 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x101770 y101770 105457 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c101770

def x101184 : List ℕ := [13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y101184 : List ℕ := [66047, 48767, 38183, 37591, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c101184 : search [(x101770, y101770, 105457)] 1000 x101184 y101184 52729 (opens x101184) (succProd x101184) x101184.prod (cands x101184 52729) = true := by decide +kernel
theorem d101184 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x101184 y101184 52729 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d101770 C) _ _ _ _ (by norm_num) c101184

def x100423 : List ℕ := [13183, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y100423 : List ℕ := [37591, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c100423 : search [(x101184, y101184, 52729)] 1000 x100423 y100423 26365 (opens x100423) (succProd x100423) x100423.prod (cands x100423 26365) = true := by decide +kernel
theorem d100423 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x100423 y100423 26365 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d101184 C) _ _ _ _ (by norm_num) c100423

def x102897 : List ℕ := [14207, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y102897 : List ℕ := [26161, 16381, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c102897 : search [] 1000 x102897 y102897 56825 (opens x102897) (succProd x102897) x102897.prod (cands x102897 56825) = true := by decide +kernel
theorem d102897 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x102897 y102897 56825 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c102897

def x104409 : List ℕ := [70457, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y104409 : List ℕ := [75181, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c104409 : search [] 1000 x104409 y104409 70457 (opens x104409) (succProd x104409) x104409.prod (cands x104409 70457) = true := by decide +kernel
theorem d104409 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x104409 y104409 70457 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c104409

def x105297 : List ℕ := [210943, 131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y105297 : List ℕ := [786431, 563663, 528383, 524287, 393143, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c105297 : search [] 1000 x105297 y105297 843769 (opens x105297) (succProd x105297) x105297.prod (cands x105297 843769) = true := by decide +kernel
theorem d105297 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x105297 y105297 843769 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c105297

def x106071 : List ℕ := [524287, 393143, 131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y106071 : List ℕ := [566911, 210943, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c106071 : search [] 1000 x106071 y106071 1048573 (opens x106071) (succProd x106071) x106071.prod (cands x106071 1048573) = true := by decide +kernel
theorem d106071 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x106071 y106071 1048573 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c106071

def x107709 : List ℕ := [2405791, 566911, 563663, 524287, 131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y107709 : List ℕ := [4194271, 1048573, 528383, 393143, 210943, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c107709 : search [] 1000 x107709 y107709 4811581 (opens x107709) (succProd x107709) x107709.prod (cands x107709 4811581) = true := by decide +kernel
theorem d107709 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x107709 y107709 4811581 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c107709

def x107379 : List ℕ := [563663, 524287, 131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y107379 : List ℕ := [528383, 393143, 210943, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c107379 : search [(x107709, y107709, 4811581)] 1000 x107379 y107379 563663 (opens x107379) (succProd x107379) x107379.prod (cands x107379 563663) = true := by decide +kernel
theorem d107379 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x107379 y107379 563663 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d107709 C) _ _ _ _ (by norm_num) c107379

def x108542 : List ℕ := [524287, 131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y108542 : List ℕ := [563663, 528383, 393143, 210943, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c108542 : search [] 1000 x108542 y108542 524287 (opens x108542) (succProd x108542) x108542.prod (cands x108542 524287) = true := by decide +kernel
theorem d108542 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x108542 y108542 524287 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c108542

def x106846 : List ℕ := [131071, 75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y106846 : List ℕ := [393143, 210943, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c106846 : search [(x107379, y107379, 563663), (x108542, y108542, 524287)] 1000 x106846 y106846 524281 (opens x106846) (succProd x106846) x106846.prod (cands x106846 524281) = true := by decide +kernel
theorem d106846 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x106846 y106846 524281 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d107379 C
    · exact d108542 C) _ _ _ _ (by norm_num) c106846

def x105010 : List ℕ := [75181, 37591, 16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y105010 : List ℕ := [70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c105010 : search [(x105297, y105297, 843769), (x106071, y106071, 1048573), (x106846, y106846, 524281)] 1000 x105010 y105010 75181 (opens x105010) (succProd x105010) x105010.prod (cands x105010 75181) = true := by decide +kernel
theorem d105010 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x105010 y105010 75181 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d105297 C
    · exact d106071 C
    · exact d106846 C) _ _ _ _ (by norm_num) c105010

def x104122 : List ℕ := [37591, 16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y104122 : List ℕ := [39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c104122 : search [(x104409, y104409, 70457), (x105010, y105010, 75181)] 1000 x104122 y104122 37591 (opens x104122) (succProd x104122) x104122.prod (cands x104122 37591) = true := by decide +kernel
theorem d104122 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x104122 y104122 37591 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d104409 C
    · exact d105010 C) _ _ _ _ (by norm_num) c104122

def x110531 : List ℕ := [16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y110531 : List ℕ := [53147, 48767, 39551, 38183, 37591, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c110531 : search [] 1000 x110531 y110531 65521 (opens x110531) (succProd x110531) x110531.prod (cands x110531 65521) = true := by decide +kernel
theorem d110531 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x110531 y110531 65521 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c110531

def x103477 : List ℕ := [16381, 11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y103477 : List ℕ := [14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c103477 : search [(x104122, y104122, 37591), (x110531, y110531, 65521)] 1000 x103477 y103477 16381 (opens x103477) (succProd x103477) x103477.prod (cands x103477 16381) = true := by decide +kernel
theorem d103477 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x103477 y103477 16381 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d104122 C
    · exact d110531 C) _ _ _ _ (by norm_num) c103477

def x111599 : List ℕ := [11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y111599 : List ℕ := [26573, 26161, 16381, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c111599 : search [] 1000 x111599 y111599 23485 (opens x111599) (succProd x111599) x111599.prod (cands x111599 23485) = true := by decide +kernel
theorem d111599 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x111599 y111599 23485 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c111599

def x102514 : List ℕ := [11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y102514 : List ℕ := [13183, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c102514 : search [(x102897, y102897, 56825), (x103477, y103477, 16381), (x111599, y111599, 23485)] 1000 x102514 y102514 11743 (opens x102514) (succProd x102514) x102514.prod (cands x102514 11743) = true := by decide +kernel
theorem d102514 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x102514 y102514 11743 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d102897 C
    · exact d103477 C
    · exact d111599 C) _ _ _ _ (by norm_num) c102514

def x94481 : List ℕ := [11743, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y94481 : List ℕ := [9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c94481 : search [(x94498, y94498, 524281), (x95173, y95173, 132089), (x95817, y95817, 75181), (x100423, y100423, 26365), (x102514, y102514, 11743)] 1000 x94481 y94481 11743 (opens x94481) (succProd x94481) x94481.prod (cands x94481 11743) = true := by decide +kernel
theorem d94481 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x94481 y94481 11743 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d94498 C
    · exact d95173 C
    · exact d95817 C
    · exact d100423 C
    · exact d102514 C) _ _ _ _ (by norm_num) c94481

def x112592 : List ℕ := [37591, 16381, 13183, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y112592 : List ℕ := [33023, 14207, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c112592 : search [] 1000 x112592 y112592 37591 (opens x112592) (succProd x112592) x112592.prod (cands x112592 37591) = true := by decide +kernel
theorem d112592 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x112592 y112592 37591 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c112592

def x112480 : List ℕ := [13183, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y112480 : List ℕ := [14207, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c112480 : search [(x112592, y112592, 37591)] 1000 x112480 y112480 13183 (opens x112480) (succProd x112480) x112480.prod (cands x112480 13183) = true := by decide +kernel
theorem d112480 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x112480 y112480 13183 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d112592 C) _ _ _ _ (by norm_num) c112480

def x113905 : List ℕ := [909247, 524287, 131071, 52321, 26161, 16381, 14207, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y113905 : List ℕ := [1674271, 1048573, 504991, 56827, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c113905 : search [] 1000 x113905 y113905 1818493 (opens x113905) (succProd x113905) x113905.prod (cands x113905 1818493) = true := by decide +kernel
theorem d113905 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x113905 y113905 1818493 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c113905

def x114711 : List ℕ := [1048573, 524287, 131071, 52321, 26161, 16381, 14207, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y114711 : List ℕ := [2019967, 1674271, 909247, 504991, 56827, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c114711 : search [] 1000 x114711 y114711 2097145 (opens x114711) (succProd x114711) x114711.prod (cands x114711 2097145) = true := by decide +kernel
theorem d114711 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x114711 y114711 2097145 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c114711

def x114524 : List ℕ := [524287, 131071, 52321, 26161, 16381, 14207, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y114524 : List ℕ := [909247, 504991, 56827, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c114524 : search [(x114711, y114711, 2097145)] 1000 x114524 y114524 1048573 (opens x114524) (succProd x114524) x114524.prod (cands x114524 1048573) = true := by decide +kernel
theorem d114524 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x114524 y114524 1048573 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d114711 C) _ _ _ _ (by norm_num) c114524

def x113714 : List ℕ := [26161, 16381, 14207, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y113714 : List ℕ := [13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c113714 : search [(x113905, y113905, 1818493), (x114524, y114524, 1048573)] 1000 x113714 y113714 52321 (opens x113714) (succProd x113714) x113714.prod (cands x113714 52321) = true := by decide +kernel
theorem d113714 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x113714 y113714 52321 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d113905 C
    · exact d114524 C) _ _ _ _ (by norm_num) c113714

def x116393 : List ℕ := [16381, 8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y116393 : List ℕ := [14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c116393 : search [] 1000 x116393 y116393 16381 (opens x116393) (succProd x116393) x116393.prod (cands x116393 16381) = true := by decide +kernel
theorem d116393 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x116393 y116393 16381 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c116393

def x112222 : List ℕ := [8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y112222 : List ℕ := [11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c112222 : search [(x112480, y112480, 13183), (x113714, y113714, 52321), (x116393, y116393, 16381)] 1000 x112222 y112222 8191 (opens x112222) (succProd x112222) x112222.prod (cands x112222 8191) = true := by decide +kernel
theorem d112222 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x112222 y112222 8191 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d112480 C
    · exact d113714 C
    · exact d116393 C) _ _ _ _ (by norm_num) c112222

def x70593 : List ℕ := [8191, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y70593 : List ℕ := [8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c70593 : search [(x70596, y70596, 9397), (x91028, y91028, 93937), (x93639, y93639, 1048573), (x94481, y94481, 11743), (x112222, y112222, 8191)] 1000 x70593 y70593 8191 (opens x70593) (succProd x70593) x70593.prod (cands x70593 8191) = true := by decide +kernel
theorem d70593 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x70593 y70593 8191 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d70596 C
    · exact d91028 C
    · exact d93639 C
    · exact d94481 C
    · exact d112222 C) _ _ _ _ (by norm_num) c70593

def x117296 : List ℕ := [35227, 18793, 9397, 8807, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y117296 : List ℕ := [13183, 8191, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c117296 : search [] 1000 x117296 y117296 70453 (opens x117296) (succProd x117296) x117296.prod (cands x117296 70453) = true := by decide +kernel
theorem d117296 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x117296 y117296 70453 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c117296

def x118097 : List ℕ := [9397, 127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y118097 : List ℕ := [9887, 8807, 8191, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c118097 : search [] 1000 x118097 y118097 9397 (opens x118097) (succProd x118097) x118097.prod (cands x118097 9397) = true := by decide +kernel
theorem d118097 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x118097 y118097 9397 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c118097

def x117263 : List ℕ := [127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y117263 : List ℕ := [8191, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c117263 : search [(x117296, y117296, 70453), (x118097, y118097, 9397)] 1000 x117263 y117263 8065 (opens x117263) (succProd x117263) x117263.prod (cands x117263 8065) = true := by decide +kernel
theorem d117263 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x117263 y117263 8065 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d117296 C
    · exact d118097 C) _ _ _ _ (by norm_num) c117263

def x56132 : List ℕ := [127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y56132 : List ℕ := [7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c56132 : search [(x56163, y56163, 243841), (x57787, y57787, 131041), (x62704, y62704, 32761), (x63354, y63354, 7621), (x64068, y64068, 105457), (x66830, y66830, 17613), (x70593, y70593, 8191), (x117263, y117263, 8065)] 1000 x56132 y56132 4033 (opens x56132) (succProd x56132) x56132.prod (cands x56132 4033) = true := by decide +kernel
theorem d56132 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56132 y56132 4033 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d56163 C
    · exact d57787 C
    · exact d62704 C
    · exact d63354 C
    · exact d64068 C
    · exact d66830 C
    · exact d70593 C
    · exact d117263 C) _ _ _ _ (by norm_num) c56132

def x28203 : List ℕ := [127, 103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y28203 : List ℕ := [4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c28203 : search [(x29072, y29072, 32761), (x41362, y41362, 6143), (x48403, y48403, 7103), (x56132, y56132, 4033)] 1000 x28203 y28203 4033 (opens x28203) (succProd x28203) x28203.prod (cands x28203 4033) = true := by decide +kernel
theorem d28203 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x28203 y28203 4033 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d29072 C
    · exact d41362 C
    · exact d48403 C
    · exact d56132 C) _ _ _ _ (by norm_num) c28203

def x119203 : List ℕ := [103, 43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y119203 : List ℕ := [127, 73, 47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c119203 : search [] 1000 x119203 y119203 103 (opens x119203) (succProd x119203) x119203.prod (cands x119203 103) = true := by decide +kernel
theorem d119203 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x119203 y119203 103 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c119203

def x11 : List ℕ := [43, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y11 : List ℕ := [47, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c11 : search [(x38, y38, 8221), (x605, y605, 4097), (x2984, y2984, 5857), (x12664, y12664, 1529), (x26329, y26329, 101761), (x27616, y27616, 8253), (x28203, y28203, 4033), (x119203, y119203, 103)] 1000 x11 y11 43 (opens x11) (succProd x11) x11.prod (cands x11 43) = true := by decide +kernel
theorem d11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11 y11 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d38 C
    · exact d605 C
    · exact d2984 C
    · exact d12664 C
    · exact d26329 C
    · exact d27616 C
    · exact d28203 C
    · exact d119203 C) _ _ _ _ (by norm_num) c11

def x120446 : List ℕ := [1627, 733, 127, 103, 47, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y120446 : List ℕ := [1033, 823, 751, 73, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c120446 : search [] 1000 x120446 y120446 1627 (opens x120446) (succProd x120446) x120446.prod (cands x120446 1627) = true := by decide +kernel
theorem d120446 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x120446 y120446 1627 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c120446

def x121668 : List ℕ := [210943, 131071, 8191, 6007, 1627, 751, 127, 103, 47, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y121668 : List ℕ := [26161, 16381, 13183, 11743, 3253, 823, 733, 73, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c121668 : search [] 1000 x121668 y121668 210943 (opens x121668) (succProd x121668) x121668.prod (cands x121668 210943) = true := by decide +kernel
theorem d121668 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x121668 y121668 210943 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c121668

def x122809 : List ℕ := [262111, 131071, 8191, 6007, 1627, 751, 127, 103, 47, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y122809 : List ℕ := [335161, 210943, 26161, 16381, 13183, 11743, 3253, 823, 733, 73, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c122809 : search [] 1000 x122809 y122809 262111 (opens x122809) (succProd x122809) x122809.prod (cands x122809 262111) = true := by decide +kernel
theorem d122809 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x122809 y122809 262111 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c122809

def x123417 : List ℕ := [131071, 8191, 6007, 1627, 751, 127, 103, 47, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y123417 : List ℕ := [262111, 210943, 26161, 16381, 13183, 11743, 3253, 823, 733, 73, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c123417 : search [] 1000 x123417 y123417 262141 (opens x123417) (succProd x123417) x123417.prod (cands x123417 262141) = true := by decide +kernel
theorem d123417 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x123417 y123417 262141 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c123417

def x123994 : List ℕ := [8191, 6007, 1627, 751, 127, 103, 47, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y123994 : List ℕ := [131071, 26161, 16381, 13183, 11743, 3253, 823, 733, 73, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c123994 : search [] 1000 x123994 y123994 131041 (opens x123994) (succProd x123994) x123994.prod (cands x123994 131041) = true := by decide +kernel
theorem d123994 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x123994 y123994 131041 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c123994

def x121653 : List ℕ := [6007, 1627, 751, 127, 103, 47, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y121653 : List ℕ := [3253, 823, 733, 73, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c121653 : search [(x121668, y121668, 210943), (x122809, y122809, 262111), (x123417, y123417, 262141), (x123994, y123994, 131041)] 1000 x121653 y121653 6007 (opens x121653) (succProd x121653) x121653.prod (cands x121653 6007) = true := by decide +kernel
theorem d121653 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x121653 y121653 6007 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d121668 C
    · exact d122809 C
    · exact d123417 C
    · exact d123994 C) _ _ _ _ (by norm_num) c121653

def x125011 : List ℕ := [8191, 1627, 751, 127, 103, 47, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y125011 : List ℕ := [6007, 3253, 823, 733, 73, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c125011 : search [] 1000 x125011 y125011 8191 (opens x125011) (succProd x125011) x125011.prod (cands x125011 8191) = true := by decide +kernel
theorem d125011 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x125011 y125011 8191 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c125011

def x121180 : List ℕ := [751, 127, 103, 47, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y121180 : List ℕ := [823, 733, 73, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c121180 : search [(x121653, y121653, 6007), (x125011, y125011, 8191)] 1000 x121180 y121180 1501 (opens x121180) (succProd x121180) x121180.prod (cands x121180 1501) = true := by decide +kernel
theorem d121180 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x121180 y121180 1501 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d121653 C
    · exact d125011 C) _ _ _ _ (by norm_num) c121180

def x126192 : List ℕ := [127, 103, 47, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y126192 : List ℕ := [751, 733, 73, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c126192 : search [] 1000 x126192 y126192 505 (opens x126192) (succProd x126192) x126192.prod (cands x126192 505) = true := by decide +kernel
theorem d126192 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x126192 y126192 505 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c126192

def x120235 : List ℕ := [47, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y120235 : List ℕ := [43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c120235 : search [(x120446, y120446, 1627), (x121180, y121180, 1501), (x126192, y126192, 505)] 1000 x120235 y120235 47 (opens x120235) (succProd x120235) x120235.prod (cands x120235 47) = true := by decide +kernel
theorem d120235 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x120235 y120235 47 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d120446 C
    · exact d121180 C
    · exact d126192 C) _ _ _ _ (by norm_num) c120235

def x127330 : List ℕ := [4194271, 131071, 16381, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y127330 : List ℕ := [17137663, 2125471, 1723807, 1209631, 962431, 524287, 372871, 240607, 210943, 149503, 74167, 66943, 26161, 18541, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c127330 : search [] 1000 x127330 y127330 16777081 (opens x127330) (succProd x127330) x127330.prod (cands x127330 16777081) = true := by decide +kernel
theorem d127330 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x127330 y127330 16777081 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c127330

def x126977 : List ℕ := [131071, 16381, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y126977 : List ℕ := [2125471, 1723807, 1209631, 962431, 524287, 372871, 240607, 210943, 149503, 74167, 66943, 26161, 18541, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c126977 : search [(x127330, y127330, 16777081)] 1000 x126977 y126977 4194241 (opens x126977) (succProd x126977) x126977.prod (cands x126977 4194241) = true := by decide +kernel
theorem d126977 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x126977 y126977 4194241 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d127330 C) _ _ _ _ (by norm_num) c126977

def x128526 : List ℕ := [16381, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y128526 : List ℕ := [149503, 131071, 74167, 66943, 26161, 18541, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c128526 : search [] 1000 x128526 y128526 131041 (opens x128526) (succProd x128526) x128526.prod (cands x128526 131041) = true := by decide +kernel
theorem d128526 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x128526 y128526 131041 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c128526

def x129330 : List ℕ := [210943, 131071, 18541, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y129330 : List ℕ := [262111, 66943, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c129330 : search [] 1000 x129330 y129330 421885 (opens x129330) (succProd x129330) x129330.prod (cands x129330 421885) = true := by decide +kernel
theorem d129330 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x129330 y129330 421885 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c129330

def x130606 : List ℕ := [1209631, 524287, 262111, 131071, 18541, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y130606 : List ℕ := [1048573, 524221, 210943, 66943, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c130606 : search [] 1000 x130606 y130606 1209631 (opens x130606) (succProd x130606) x130606.prod (cands x130606 1209631) = true := by decide +kernel
theorem d130606 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x130606 y130606 1209631 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c130606

def x130320 : List ℕ := [262111, 131071, 18541, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y130320 : List ℕ := [524221, 210943, 66943, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c130320 : search [(x130606, y130606, 1209631)] 1000 x130320 y130320 524221 (opens x130320) (succProd x130320) x130320.prod (cands x130320 524221) = true := by decide +kernel
theorem d130320 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x130320 y130320 524221 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d130606 C) _ _ _ _ (by norm_num) c130320

def x129939 : List ℕ := [131071, 18541, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y129939 : List ℕ := [210943, 66943, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c129939 : search [(x130320, y130320, 524221)] 1000 x129939 y129939 131071 (opens x129939) (succProd x129939) x129939.prod (cands x129939 131071) = true := by decide +kernel
theorem d129939 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x129939 y129939 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d130320 C) _ _ _ _ (by norm_num) c129939

def x132729 : List ℕ := [1048447, 524287, 131071, 52321, 26161, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y132729 : List ℕ := [1048573, 262111, 149503, 66943, 18541, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c132729 : search [] 1000 x132729 y132729 1048447 (opens x132729) (succProd x132729) x132729.prod (cands x132729 1048447) = true := by decide +kernel
theorem d132729 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x132729 y132729 1048447 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c132729

def x132197 : List ℕ := [131071, 52321, 26161, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y132197 : List ℕ := [149503, 66943, 18541, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c132197 : search [(x132729, y132729, 1048447)] 1000 x132197 y132197 131071 (opens x132197) (succProd x132197) x132197.prod (cands x132197 131071) = true := by decide +kernel
theorem d132197 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x132197 y132197 131071 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d132729 C) _ _ _ _ (by norm_num) c132197

def x133896 : List ℕ := [26161, 8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y133896 : List ℕ := [52321, 18541, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c133896 : search [] 1000 x133896 y133896 52321 (opens x133896) (succProd x133896) x133896.prod (cands x133896 52321) = true := by decide +kernel
theorem d133896 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x133896 y133896 52321 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c133896

def x132188 : List ℕ := [8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y132188 : List ℕ := [18541, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c132188 : search [(x132197, y132197, 131071), (x133896, y133896, 52321)] 1000 x132188 y132188 16381 (opens x132188) (succProd x132188) x132188.prod (cands x132188 16381) = true := by decide +kernel
theorem d132188 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x132188 y132188 16381 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d132197 C
    · exact d133896 C) _ _ _ _ (by norm_num) c132188

def x126941 : List ℕ := [8191, 523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y126941 : List ℕ := [13183, 11743, 9343, 823, 733, 47, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c126941 : search [(x126977, y126977, 4194241), (x128526, y128526, 131041), (x129330, y129330, 421885), (x129939, y129939, 131071), (x132188, y132188, 16381)] 1000 x126941 y126941 16381 (opens x126941) (succProd x126941) x126941.prod (cands x126941 16381) = true := by decide +kernel
theorem d126941 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x126941 y126941 16381 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d126977 C
    · exact d128526 C
    · exact d129330 C
    · exact d129939 C
    · exact d132188 C) _ _ _ _ (by norm_num) c126941

def x135593 : List ℕ := [523, 131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y135593 : List ℕ := [9343, 8191, 823, 733, 47, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c135593 : search [] 1000 x135593 y135593 8353 (opens x135593) (succProd x135593) x135593.prod (cands x135593 8353) = true := by decide +kernel
theorem d135593 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x135593 y135593 8353 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c135593

def x126925 : List ℕ := [131, 127, 103, 73, 37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y126925 : List ℕ := [47, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c126925 : search [(x126941, y126941, 16381), (x135593, y135593, 8353)] 1000 x126925 y126925 521 (opens x126925) (succProd x126925) x126925.prod (cands x126925 521) = true := by decide +kernel
theorem d126925 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x126925 y126925 521 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d126941 C
    · exact d135593 C) _ _ _ _ (by norm_num) c126925

def x126919 : List ℕ := [37, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y126919 : List ℕ := [47, 43, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c126919 : search [(x126925, y126925, 521)] 1000 x126919 y126919 73 (opens x126919) (succProd x126919) x126919.prod (cands x126919 73) = true := by decide +kernel
theorem d126919 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x126919 y126919 73 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d126925 C) _ _ _ _ (by norm_num) c126919

def x137422 : List ℕ := [19423, 8191, 6007, 823, 751, 733, 607, 127, 103, 47, 43, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y137422 : List ℕ := [16381, 1213, 151, 37, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c137422 : search [] 1000 x137422 y137422 77689 (opens x137422) (succProd x137422) x137422.prod (cands x137422 77689) = true := by decide +kernel
theorem d137422 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x137422 y137422 77689 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c137422

def x137098 : List ℕ := [733, 607, 127, 103, 47, 43, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y137098 : List ℕ := [151, 37, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c137098 : search [(x137422, y137422, 77689)] 1000 x137098 y137098 733 (opens x137098) (succProd x137098) x137098.prod (cands x137098 733) = true := by decide +kernel
theorem d137098 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x137098 y137098 733 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d137422 C) _ _ _ _ (by norm_num) c137098

def x137088 : List ℕ := [43, 19, 13, 11, 7, 5, 367, 23, 31, 61]
def y137088 : List ℕ := [37, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c137088 : search [(x137098, y137098, 733)] 1000 x137088 y137088 43 (opens x137088) (succProd x137088) x137088.prod (cands x137088 43) = true := by decide +kernel
theorem d137088 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x137088 y137088 43 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d137098 C) _ _ _ _ (by norm_num) c137088

def x5 : List ℕ := [13, 11, 7, 5, 367, 23, 31, 61]
def y5 : List ℕ := [5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c5 : search [(x11, y11, 43), (x120235, y120235, 47), (x126919, y126919, 73), (x137088, y137088, 43)] 1000 x5 y5 13 (opens x5) (succProd x5) x5.prod (cands x5 13) = true := by decide +kernel
theorem d5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5 y5 13 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d11 C
    · exact d120235 C
    · exact d126919 C
    · exact d137088 C) _ _ _ _ (by norm_num) c5

def x139909 : List ℕ := [11, 7, 5, 367, 23, 31, 61]
def y139909 : List ℕ := [13, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c139909 : search [] 1000 x139909 y139909 11 (opens x139909) (succProd x139909) x139909.prod (cands x139909 11) = true := by decide +kernel
theorem d139909 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x139909 y139909 11 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c139909

def x140478 : List ℕ := [7, 5, 367, 23, 31, 61]
def y140478 : List ℕ := [11, 5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c140478 : search [] 1000 x140478 y140478 13 (opens x140478) (succProd x140478) x140478.prod (cands x140478 13) = true := by decide +kernel
theorem d140478 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x140478 y140478 13 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c140478

def x0 : List ℕ := [367, 23, 31, 61]
def y0 : List ℕ := [5503, 3]
set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
theorem c0 : search [(x5, y5, 13), (x139909, y139909, 11), (x140478, y140478, 13)] 1000 x0 y0 3 (opens x0) (succProd x0) x0.prod (cands x0 3) = true := by decide +kernel
theorem d0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x0 y0 3 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d5 C
    · exact d139909 C
    · exact d140478 C) _ _ _ _ (by norm_num) c0

#print axioms d0
end OMA.P_Erdos1052_z3_e5_fermat33_part2
