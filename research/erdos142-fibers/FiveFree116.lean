import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace FiveFree116
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def FiveFree (A : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0<d → ¬(∀ i : Fin 5, a+i.val*d∈A)

def bits : ℕ := 0xee785ef33d2f719e17acc243db1ef
def witness := (range 116).filter (fun i => bits.testBit i=true)

theorem weight : witness.card=68 := by decide +kernel

theorem witness_free : FiveFree witness := by
  have audit : ∀ a : Fin 116, ∀ d : Fin 29, 0<d.val → a.val+4*d.val<116 →
      ¬(∀ i : Fin 5,bits.testBit (a.val+i.val*d.val)=true) := by decide +kernel
  intro a d positive run
  have h := mem_range.mp (mem_filter.mp (run (4 : Fin 5))).1
  change a+4*d<116 at h
  apply audit ⟨a,by omega⟩ ⟨d,by omega⟩ positive h
  intro i
  exact (mem_filter.mp (run i)).2

theorem exact_of_115
    (known : ∀ A : Finset ℕ, A⊆range 115 → FiveFree A → A.card≤67) :
    (∃ A : Finset ℕ, A⊆range 116 ∧ FiveFree A ∧ A.card=68) ∧
    (∀ A : Finset ℕ, A⊆range 116 → FiveFree A → A.card≤68) := by
  refine ⟨⟨witness,filter_subset ..,witness_free,weight⟩,?_⟩
  intro A inside free
  have sub : A.erase 115⊆range 115 := by
    intro p hp
    have less := mem_range.mp (inside (mem_of_mem_erase hp))
    have ne := ne_of_mem_erase hp
    exact mem_range.mpr (by omega)
  have safe : FiveFree (A.erase 115) := by
    intro a d pos run
    exact free a d pos (fun i => mem_of_mem_erase (run i))
  have bound := known _ sub safe
  by_cases top : 115∈A
  · have card := card_erase_add_one top
    omega
  · rw [erase_eq_of_notMem top] at bound
    omega

#print axioms witness_free
#print axioms exact_of_115
end FiveFree116
