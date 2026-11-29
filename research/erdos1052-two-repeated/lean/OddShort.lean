import Records
import PrimeTable
namespace TwoCoreOddShort
open TwoCorePrimeTable TwoCoreLedger TwoCoreRecords
set_option maxRecDepth 90000
set_option maxHeartbeats 0
def entries : List Entry := [
⟨157489,7,[(2,4),(3,1),(17,1),(193,1)]⟩,
⟨159589,2,[(2,2),(3,2),(11,1),(13,1),(31,1)]⟩,
⟨301669,2,[(2,2),(3,1),(23,1),(1093,1)]⟩,
⟨588043,2,[(2,1),(3,2),(7,1),(13,1),(359,1)]⟩,
⟨971053,6,[(2,2),(3,1),(19,1),(4259,1)]⟩,
⟨2352173,2,[(2,2),(588043,1)]⟩,
⟨3525859,2,[(2,1),(3,2),(7,1),(27983,1)]⟩,
⟨5247019,10,[(2,1),(3,4),(7,2),(661,1)]⟩,
⟨22620133,2,[(2,2),(3,2),(17,1),(23,1),(1607,1)]⟩,
⟨62924557,5,[(2,2),(3,1),(661,1),(7933,1)]⟩,
⟨326011177801,19,[(2,3),(3,2),(5,2),(7,1),(11,1),(2352173,1)]⟩,
⟨3896401840682879646343,5,[(2,1),(3,2),(7,1),(619,1),(661,1),(3631,1),(3967,1),(5247019,1)]⟩]
def get (i : ℕ) := entries[i]!
def slot (q : ℕ) := entries.findIdx (fun e => e.p==q)
def P := marked 100000 entries.length get slot
theorem primes (p : ℕ) (ok : P p=true) : p.Prime := by
  apply sound 100000 entries.length get slot _ p ok
  intro i hi
  have checked : (List.range entries.length).all (fun j => valid P (get j))=true := by decide +kernel
  exact List.all_eq_true.mp checked i (List.mem_range.mpr hi)

def bases : List ℕ := [3967,7933,8191,16381,19423]
def primesBelow : List ℕ := [3,5,7,11,13,17,19,23,29,31]
def record : ℕ → ℕ → Record
  | 3967,3 => .known 7 []
  | 3967,5 => .forbidden 11 []
  | 3967,7 => .forbidden 1973 [3896401840682879646343]
  | 3967,11 => .forbidden 23 []
  | 3967,13 => .forbidden 79 []
  | 3967,17 => .forbidden 307 []
  | 3967,19 => .forbidden 139 [971053]
  | 3967,23 => .forbidden 47 []
  | 3967,29 => .forbidden 59 []
  | 3967,31 => .square 31 []
  | 7933,3 => .forbidden 197 [62924557]
  | 7933,5 => .forbidden 11 []
  | 7933,7 => .known 5 [3525859]
  | 7933,11 => .forbidden 23 []
  | 7933,13 => .forbidden 79 []
  | 7933,17 => .forbidden 919 []
  | 7933,19 => .forbidden 1289 [15467]
  | 7933,23 => .forbidden 139 []
  | 7933,29 => .known 3 [5801]
  | 7933,31 => .forbidden 1427 []
  | 8191,3 => .forbidden 193 []
  | 8191,5 => .forbidden 11 []
  | 8191,7 => .forbidden 29 []
  | 8191,11 => .forbidden 17 [326011177801]
  | 8191,13 => .forbidden 53 []
  | 8191,17 => .known 5 [157489]
  | 8191,19 => .forbidden 229 []
  | 8191,23 => .forbidden 47 []
  | 8191,29 => .forbidden 17 [21751,2719]
  | 8191,31 => .forbidden 1489 []
  | 16381,3 => .forbidden 37 []
  | 16381,5 => .forbidden 11 []
  | 16381,7 => .forbidden 71 []
  | 16381,11 => .forbidden 23 []
  | 16381,13 => .forbidden 53 []
  | 16381,17 => .forbidden 137 []
  | 16381,19 => .forbidden 419 []
  | 16381,23 => .forbidden 97 [301669]
  | 16381,29 => .forbidden 59 []
  | 16381,31 => .known 5 [159589]
  | 19423,3 => .known 7 []
  | 19423,5 => .forbidden 11 []
  | 19423,7 => .forbidden 29 []
  | 19423,11 => .forbidden 23 []
  | 19423,13 => .forbidden 53 []
  | 19423,17 => .forbidden 419 [22620133]
  | 19423,19 => .forbidden 229 []
  | 19423,23 => .forbidden 461 []
  | 19423,29 => .known 3 [4583]
  | 19423,31 => .forbidden 373 []
  | _,_ => .forbidden 0 []
theorem certificates : bases.all (fun w => primesBelow.all (fun j =>
    verifies P w j (record w j)))=true := by decide +kernel

theorem exclude {n w z t j : ℕ} (m : Model n w z) (big : 20≤t) (zd : z∣Nat.fermatNumber t)
    (res : z%3=2) (bw : w∈bases) (jj : j∈primesBelow) (odd : Odd (n.factorization w)) :
    ¬j∣n.factorization w := by
  rintro ⟨b,hb⟩
  have ob : Odd b := Nat.Odd.of_mul_right (hb ▸ odd)
  obtain ⟨k,hk⟩ := ob
  have checked := List.all_eq_true.mp (List.all_eq_true.mp certificates w bw) j jj
  exact rejects m res (fermat_period m big zd) ⟨k,by rw [hb,hk]⟩ primes checked

theorem lower {n w z t : ℕ} (m : Model n w z) (big : 20≤t) (zd : z∣Nat.fermatNumber t)
    (res : z%3=2) (bw : w∈bases) (odd : Odd (n.factorization w)) : 37≤n.factorization w := by
  let f:=n.factorization w
  have ⟨wp,_,sq⟩ := (m.repeated w).mpr (Or.inl rfl)
  have lo : 2≤f := (wp.pow_dvd_iff_le_factorization m.unit.2.ne').mp sq
  by_contra! small
  have tab : (List.range 37).all (fun k => decide (k<2 ∨ k%2=0 ∨ (k.minFac∈primesBelow)))=true := by decide +kernel
  have choice := of_decide_eq_true (List.all_eq_true.mp tab f (List.mem_range.mpr small))
  have j : f.minFac∈primesBelow := by
    rcases choice with lt|even|mem
    · omega
    · obtain ⟨k,hk⟩ := odd
      change f=2*k+1 at hk
      omega
    · exact mem
  exact exclude m big zd res bw j odd (Nat.minFac_dvd f)

#print axioms lower
end TwoCoreOddShort
