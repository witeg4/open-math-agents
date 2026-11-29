import CyclicTripleBudget
import TripleTranslate
import TripleAveraging

namespace TripleWitness

open Finset CyclicTripleBudget

theorem from_free {N K : ℕ} {A B : Finset ℕ} (sub : B⊆A) (bn : B.Nonempty)
    (free : ThreeAPFree (B : Set ℕ)) (cost : A.card^3≤K*N*B.card^2) :
    Witness A N K := by
  refine ⟨B,sub,bn,1,fun _ => 0,∅,?_,?_⟩
  · intro a t ht h0 h1 h2 _ _
    have eq : a=a+t := free h0 h1 h2 (by omega)
    omega
  · simpa [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_right B.card cost

theorem by_mixed_sumset {N K : ℕ} {A D : Finset ℕ} (ha : A.Nonempty) (hd : D.Nonempty)
    (free : ThreeAPFree (D : Set ℕ))
    (budget : A.card*(TripleTranslate.sums A D).card^2 ≤ K*N*D.card^2) :
    Witness A N K := by
  obtain ⟨B,sub,bn,bf,overlap⟩ := TripleTranslate.overlap ha hd free
  apply from_free sub bn bf
  apply Nat.le_of_mul_le_mul_left (c:=D.card^2) _ (pow_pos (card_pos.mpr hd) 2)
  calc D.card^2*A.card^3 = A.card*(A.card*D.card)^2 := by ring
       _ ≤ A.card*((TripleTranslate.sums A D).card*B.card)^2 :=
             Nat.mul_le_mul_left _ (Nat.pow_le_pow_left overlap 2)
       _ = (A.card*(TripleTranslate.sums A D).card^2)*B.card^2 := by ring
       _ ≤ (K*N*D.card^2)*B.card^2 := Nat.mul_le_mul_right _ budget
       _ = _ := by ring

theorem by_roth {N : ℕ} {A : Finset ℕ} (ha : A.Nonempty) (pos : 0<N)
    (rangeA : A⊆Icc 1 N) (small : N*A.card≤(rothNumberNat N)^2) : Witness A N 4 := by
  obtain ⟨B,sub,bn,bf,cost⟩ := TripleTranslate.roth_size ha pos rangeA small
  exact from_free sub bn bf cost

def multSteps (A : Finset ℕ) (N m : ℕ) :=
  (triples A N).filter (fun p => m∣p.2)

/-- A cyclic template may have large density even if its translates do not tile the group. -/
theorem cyclic_subset {m N K : ℕ} [NeZero m] {A : Finset ℕ} {D : Finset (ZMod m)}
    (nonempty : A.Nonempty) (dn : D.Nonempty) (rangeA : A⊆Icc 1 N)
    (free : ∀ x t : ZMod m, x∈D → x+t∈D → x+2*t∈D → t=0)
    (budget : m^2*(A.card+(multSteps A N m).card)≤K*N*D.card^2) : Witness A N K := by
  classical
  let T := multSteps A N m
  let B (s : ZMod m) : Finset ℕ := A.filter (fun (a : ℕ) => s+(a : ZMod m)∈D)
  let E (s : ZMod m) : Finset (ℕ×ℕ) := T.filter (fun (p : ℕ×ℕ) => s+(p.1 : ZMod m)∈D)
  obtain ⟨s,_,positive,cost⟩ := TripleAveraging.choose
    (S:=univ) (b:=fun s => (B s).card) (e:=fun s => (E s).card)
    (card_pos.mpr nonempty) (card_pos.mpr dn) univ_nonempty
    (TripleAveraging.shift_mass A D (fun a => (a : ZMod m)))
    (TripleAveraging.shift_mass T D (fun p => (p.1 : ZMod m)))
    (by simpa [ZMod.card] using budget)
  refine ⟨B s,filter_subset ..,card_pos.mp positive,1,fun _ => 0,E s,?_,?_⟩
  · intro a t ht h0 h1 h2 _ _
    obtain ⟨a0,d0⟩ := mem_filter.mp h0
    obtain ⟨a1,d1⟩ := mem_filter.mp h1
    obtain ⟨a2,d2⟩ := mem_filter.mp h2
    have modzero := free (s+(a : ZMod m)) (t : ZMod m) d0
      (by simpa [Nat.cast_add,add_assoc] using d1)
      (by simpa [Nat.cast_add,Nat.cast_mul,add_assoc] using d2)
    have upper := (mem_Icc.mp (rangeA a2)).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨a0,mem_Icc.mpr ⟨ht,by omega⟩⟩,a1,a2⟩,
      (ZMod.natCast_eq_zero_iff t m).mp modzero⟩,d0⟩
  · simpa using cost

#print axioms from_free
#print axioms by_mixed_sumset
#print axioms by_roth
#print axioms cyclic_subset
end TripleWitness
