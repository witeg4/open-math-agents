import Fixed243Search

namespace Fixed243Split
open Fixed243Search

deriving instance DecidableEq for State

def front : ℕ → ℕ → State → List State
  | 0, _, s => [s]
  | k+1,L,s => (next L s).flatMap (front k (2*L))

def endLevel : ℕ → ℕ → ℕ
  | 0,L => L
  | d+1,L => endLevel d (2*L)

theorem join (d tail L : ℕ) (s : State)
    (h : (front d L s).all (closed tail (endLevel d L))=true) :
    closed (tail+d) L s=true := by
  induction d generalizing L s with
  | zero => simpa [front,endLevel] using h
  | succ d ih =>
    apply List.all_eq_true.mpr
    intro t ht
    apply ih
    apply List.all_eq_true.mpr
    intro y hy
    exact List.all_eq_true.mp h y (List.mem_flatMap.mpr ⟨t,ht,hy⟩)

end Fixed243Split
