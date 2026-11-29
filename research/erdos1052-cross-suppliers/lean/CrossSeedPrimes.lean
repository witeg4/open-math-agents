import PrimeTable
namespace CrossSeedPrimes
open TwoCorePrimeTable
set_option maxRecDepth 90000
set_option maxHeartbeats 0
def entries : List Entry := [⟨291271,15,[(2,1),(3,1),(5,1),(7,1),(19,1),(73,1)]⟩,
⟨3495253,2,[(2,2),(3,1),(291271,1)]⟩,
⟨13981013,2,[(2,2),(3495253,1)]⟩,
⟨27962027,2,[(2,1),(13981013,1)]⟩,
⟨7036874501652481,7,[(2,24),(3,1),(5,1),(27962027,1)]⟩,
⟨14073749003304961,14,[(2,25),(3,1),(5,1),(27962027,1)]⟩]
def get (i : ℕ) := entries[i]!
def slot (q : ℕ) := entries.findIdx (fun e => e.p==q)
def P := marked 100000 entries.length get slot
theorem primes (p : ℕ) (ok : P p=true) : p.Prime := by
  apply sound 100000 entries.length get slot _ p ok
  intro i hi
  have checked : (List.range entries.length).all (fun j => valid P (get j))=true := by decide +kernel
  exact List.all_eq_true.mp checked i (List.mem_range.mpr hi)

theorem first : Nat.Prime 14073749003304961 := primes _ (by decide +kernel)
theorem second : Nat.Prime 7036874501652481 := primes _ (by decide +kernel)
#print axioms first
end CrossSeedPrimes
