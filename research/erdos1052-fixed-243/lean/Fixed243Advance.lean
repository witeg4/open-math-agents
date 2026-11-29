import Fixed243Real
import Fixed243Choices
import Fixed243Selection

/-! A real support follows at least one branch of every dyadic transition. -/
namespace Fixed243Advance
open Finset Fixed243Search Fixed243Initial Fixed243Choices Fixed243Potential
open Fixed243Real Fixed243Fractions

theorem prod_ratio {C : Finset ℕ} (pos : ∀ p∈C,0<p) :
    (∏ p∈C,ratio p)=frac (∏ p∈C,(p+1)) (∏ p∈C,p) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp [frac]
  | @insert p C hp ih =>
    rw [prod_insert hp,prod_insert hp,prod_insert hp,ratio_eq (pos p (mem_insert_self ..)),
      ih (fun q h => pos q (mem_insert_of_mem h)),mul_frac]

theorem advance {L k : ℕ} {s : State} (v : Witness L s) (form : L=2^k) (large : 3≤L) :
    ∃ s'∈next L s,Nonempty (Witness (2*L) s') := by
  classical
  let C:=v.Q.filter (fun p => p<2*L)
  have sub : C⊆v.Q := filter_subset ..
  have even : 2∣L := by
    cases k with
    | zero => simp_all
    | succ j => rw [form,pow_succ]; exact dvd_mul_left ..
  have pos (p : ℕ) (_hp : p∈C) : 0<shift p := Nat.ordCompl_pos 2 (by omega)
  have small (p : ℕ) (hp : p∈C) : shift p<L := by
    have two := Fixed243Tail.small_shift (v.prime p (sub hp)).1 (v.prime p (sub hp)).2
    have hi : p<2*L := (mem_filter.mp hp).2
    have odd : ¬2∣shift p := Nat.not_dvd_ordCompl Nat.prime_two (by omega : p+1≠0)
    by_contra! big
    have eq : shift p=L := by omega
    exact odd (eq ▸ even)
  have ⟨charge,rest⟩ := Fixed243Slab.step sub (fun p h => (v.prime p h).1) v.above pos small v.bal
  let xs := grow L s.labels
  let z := Fixed243Selection.selected xs C
  have cover (p : ℕ) (hp : p∈C) : Fixed243Selection.tagged p∈xs :=
    Fixed243Coverage.grow_mem (v.prime p (sub hp)).1 (v.prime p (sub hp)).2 v.tags
      ((dvd_prod_of_mem shift hp).trans charge) (v.above p (sub hp)) (mem_filter.mp hp).2 (v.exc p (sub hp))
  have horiz := Fixed243Selection.product (fun u => u.1) cover
  have denom : tops z=∏ p∈C,p := horiz
  have numer : nums z=∏ p∈C,(p+1) := Fixed243Selection.product (fun u => u.1+1) cover
  have cost : pay z=∏ p∈C,shift p := Fixed243Selection.product (fun u => u.2) cover
  have dv : pay z∣s.labels.prod := cost ▸ charge
  have unused_ok := Fixed243Divisors.unused_ok s.labels v.tags (Nat.div_dvd_of_dvd dv)
  let s' := result s.labels z s.labels.prod [] s.num s.den
  have labels : s'.labels.prod = (s.labels.prod/(∏ p∈C,shift p))*(∏ p∈C,p) := by
    simp only [s',result,List.append_nil,List.prod_append,List.prod_reverse,unused_ok.2.1]
    rw [←cost,←denom]; rfl
  have localTag (u : ℕ × ℕ) (hu : u∈z) : u.1∈C ∧ u.2=shift u.1 := Fixed243Selection.mem hu
  have v' : Witness (2*L) s' := {
    v with
    Q := v.Q \ C
    tags := by
      intro p hp
      simp only [s',result,List.append_nil,List.mem_append,List.mem_reverse,List.mem_map] at hp
      rcases hp with h|⟨u,hu,rfl⟩
      · exact unused_ok.2.2 _ h
      · exact (v.prime _ (sub (localTag _ hu).1)).1
    numpos := by change 0<s.num*nums z; rw [numer]; exact Nat.mul_pos v.numpos (prod_pos (by intros; omega))
    denpos := by change 0<s.den*tops z; rw [denom]; exact Nat.mul_pos v.denpos (prod_pos (fun p hp => (v.prime _ (sub hp)).1.pos))
    prime := fun p hp => v.prime p (mem_sdiff.mp hp).1
    above := by
      intro p hp
      have ⟨incl,excl⟩ := mem_sdiff.mp hp
      by_contra! small
      exact excl (mem_filter.mpr ⟨incl,small⟩)
    exc := fun p hp => v.exc p (mem_sdiff.mp hp).1
    bal := labels ▸ rest
    abundance := by
      rw [v.abundance,←prod_sdiff sub (f:=ratio)]
      change _ = _ * _ * frac (s.num*nums z) (s.den*tops z) * _
      rw [←mul_frac,numer,denom,←prod_ratio (fun p hp => (v.prime p (sub hp)).1.pos)]
      ac_rfl
    }
  refine ⟨s',?_,⟨v'⟩⟩
  apply enlarge L s.labels (Fixed243Selection.sub xs C) s.labels.prod s.num s.den []
  apply all_take _ _ _ _ _ _ _ dv
  · intro u h
    rw [(localTag _ h).2]
    exact pos _ (localTag _ h).1
  · exact lower v'
  · exact unused_ok.1
  · exact upper v' (k:=k+1) (by rw [form,pow_succ]; ring) (by omega)

theorem contradiction {fuel L k : ℕ} {s : State} (v : Witness L s) (form : L=2^k)
    (large : 3≤L) (done : closed fuel L s=true) : False := by
  induction fuel generalizing L k s with
  | zero => simp [closed] at done
  | succ f ih =>
    obtain ⟨s',mem,⟨v'⟩⟩ := advance v form large
    exact ih v' (k:=k+1) (by rw [form,pow_succ]; ring) (by omega)
      ((List.all_eq_true.mp done) s' mem)

end Fixed243Advance
