import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Pure finite dyadic certificate for the fixed 243 abundance problem. -/
namespace Fixed243Search

structure State where
  labels : List ℕ
  num : ℕ
  den : ℕ
deriving Inhabited, Repr

def modAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%p
  | n+1, a =>
    let v := modAux p ((n+1)/2) (a*a%p)
    if (n+1)%2=1 then a*v%p else v
termination_by n a => n
decreasing_by omega

def trial : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def possible (p : ℕ) : Bool :=
  decide (2≤p) && trial.all (fun q => decide (p=q ∨ p%q≠0)) &&
    (trial.contains p || decide (modAux p (p-1) 2=1))

def divisors : List ℕ → List ℕ
  | [] => [1]
  | p::ps =>
    let ds := divisors ps
    (ds ++ ds.map (fun d => p*d)).eraseDups

def rootLower (L : ℕ) (labels : List ℕ) : ℕ :=
  (divisors labels).foldl (fun best d =>
    let r := 6*d-1
    if 2^34+1≤r ∧ (r-1)%2^34=0 ∧ possible r then min best r else best)
    (max (2^34+1) (6*L-1))

def upperPass (L : ℕ) (s : State) : Bool :=
  let m:=s.labels.length
  let r:=rootLower L s.labels
  decide (243*s.den*2^128*r*(L-1)^m*(L-2) ≤
    122*s.num*(2^128+1)*(r+1)*(L+1)^m*L)

def grow (L : ℕ) (labels : List ℕ) : List (ℕ × ℕ) :=
  (divisors labels).filterMap (fun d =>
    let b:=(L/d).log2+1
    let p:=2^b*d-1
    if L≤p ∧ p<2*L ∧ p≠23 ∧ p≠31 ∧ p≠61 ∧ p≠367 ∧ p≠5503 ∧ possible p
      then some (p,d) else none)

def unused : List ℕ → ℕ → List ℕ × ℕ
  | [], v => ([],v)
  | p::ps,v =>
    if v%p=0 then
      let u:=unused ps (v/p)
      (p::u.1,u.2)
    else unused ps v

def choices (L : ℕ) (labels : List ℕ) :
    List (ℕ × ℕ) → ℕ → List ℕ → ℕ → ℕ → List State
  | [], available, news, n, d =>
    if 122*n≥243*d then [] else
      let u:=unused labels available
      let s:State:=⟨u.1++news,n,d⟩
      if u.2=1 ∧ upperPass (2*L) s then [s] else []
  | (q,h)::more, available, news, n, d =>
    if 122*n≥243*d then [] else
      choices L labels more available news n d ++
      (if available%h=0 then choices L labels more (available/h) (q::news) (n*(q+1)) (d*q) else [])

def next (L : ℕ) (s : State) := choices L s.labels (grow L s.labels) s.labels.prod [] s.num s.den

def closed : ℕ → ℕ → State → Bool
  | 0,_,_ => false
  | fuel+1,L,s => (next L s).all (closed fuel (2*L))

def first : State := ⟨[3,3,3,367],24*32*62*368,23*31*61*367⟩

#eval (next 4 first).length
#eval (next 4 first).flatMap (next 8) |>.length
end Fixed243Search
