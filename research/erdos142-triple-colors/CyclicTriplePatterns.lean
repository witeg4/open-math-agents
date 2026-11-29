import CyclicTripleBudget

namespace CyclicTriplePatterns

open CyclicTripleBudget

set_option maxRecDepth 20000

set_option maxHeartbeats 5000000

private def values3 : Array (Fin 2) := #[0,0,1]

def pattern3 (x : ZMod 3) : Fin 2 := values3[x.val]?.getD 0

theorem checked3 : good 3 2 pattern3 := by
  unfold good
  decide +kernel

#print axioms checked3

private def values4 : Array (Fin 2) := #[0,0,1,1]

def pattern4 (x : ZMod 4) : Fin 2 := values4[x.val]?.getD 0

theorem checked4 : good 4 2 pattern4 := by
  unfold good
  decide +kernel

#print axioms checked4

private def values12 : Array (Fin 3) := #[0,0,1,0,0,1,1,2,2,1,2,2]

def pattern12 (x : ZMod 12) : Fin 3 := values12[x.val]?.getD 0

theorem checked12 : good 12 3 pattern12 := by
  unfold good
  decide +kernel

#print axioms checked12

private def values37 : Array (Fin 4) := #[0,1,0,2,2,3,3,1,3,1,1,2,1,3,0,0,1,3,0,3,0,2,3,3,0,2,1,2,2,0,2,0,0,1,1,3,2]

def pattern37 (x : ZMod 37) : Fin 4 := values37[x.val]?.getD 0

theorem checked37 : good 37 4 pattern37 := by
  unfold good
  decide +kernel

#print axioms checked37

end CyclicTriplePatterns
