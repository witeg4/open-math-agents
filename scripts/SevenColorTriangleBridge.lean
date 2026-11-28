import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic

/-! A weighted pendant triangle can be added across a bridge of any
available color to any already colored vertex. The three internal edge
bundles have multiplicities 2, 2, 3. -/
namespace TriangleBridge
private def table : Fin 4 → Fin 4 → ℕ := ![![0,2,2,1],![2,0,3,0],![2,3,0,0],![1,0,0,0]]
private def base : Fin 4 → Fin 4 → Finset (Fin 7) :=
  ![![∅,{0,1},{2,3},{6}],![{0,1},∅,{4,5,6},∅],![{2,3},{4,5,6},∅,∅],![{6},∅,∅,∅]]
private def shift (bridge z : Fin 7) : Fin 7 := z + (bridge-6)
private def vc (outside bridge : Fin 7) : Fin 4 → Fin 7 :=
  ![if shift bridge 4 = outside then shift bridge 5 else shift bridge 4,shift bridge 2,shift bridge 0,outside]
private def ec (bridge : Fin 7) (i j : Fin 4) : Finset (Fin 7) := (base i j).image (shift bridge)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem extend : ∀ outside bridge : Fin 7, outside ≠ bridge →
    vc outside bridge 3 = outside ∧ ec bridge 0 3 = {bridge} ∧
    (∀ i j, ec bridge i j = ec bridge j i) ∧
    (∀ i j, (ec bridge i j).card = table i j) ∧
    (∀ i j, 0 < table i j → vc outside bridge i ≠ vc outside bridge j) ∧
    (∀ i j, vc outside bridge i ∉ ec bridge i j) ∧
    (∀ i j k, j ≠ k → Disjoint (ec bridge i j) (ec bridge i k)) := by decide
end TriangleBridge
#print axioms TriangleBridge.extend
