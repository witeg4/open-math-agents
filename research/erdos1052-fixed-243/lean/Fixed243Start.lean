import Fixed243Real
import Fixed243Remove

namespace Fixed243Start
open Finset Fixed243Search Fixed243Initial Fixed243Remove Fixed243Real Fixed243Fractions Fixed243Potential

theorem prod_ratio {C : Finset ℕ} (pos : ∀ p∈C,0<p) :
    (∏ p∈C,ratio p)=frac (∏ p∈C,(p+1)) (∏ p∈C,p) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp [frac]
  | @insert p C hp ih =>
    rw [prod_insert hp,prod_insert hp,prod_insert hp,ratio_eq (pos p (mem_insert_self ..)),
      ih (fun q h => pos q (mem_insert_of_mem h)),mul_frac]

theorem known_succ {R : ℕ} (big : 367<R) :
    (∏ p∈known R,(p+1))=(R+1)*(24*32*62*368) := by
  have fresh : R∉({23,31,61,367}:Finset ℕ) := by simp; omega
  rw [known,prod_insert fresh]
  norm_num

theorem from_balance {S : Finset ℕ} {a R : ℕ} (pr : ∀ p∈S,p.Prime ∧ p≠2)
    (no3 : 3∉S) (no5503 : 5503∉S) (req : known R⊆S) (apos : 128≤a)
    (layer : 2^33∣a) (big : 2^34+1≤R) (three : R%3=2) (seed : R∣2^a+1)
    (eqn : (2^a+1)*244*(∏ p∈S,(p+1))=2^(a+1)*243*(∏ p∈S,p)) :
    Nonempty (Witness 4 first) := by
  let Q:=S \ known R
  have prR := (pr R (req (by simp [known]))).1
  have maxR : 367<R := by norm_num at big; omega
  obtain ⟨modR,formR,sr⟩ := structure_R prR big three layer seed
  have bal := start maxR req seed sr (odd_balance (by omega) pr eqn)
  refine ⟨{
    a:=a, R:=R, h:=(R+1)/6, Q:=Q, apos:=apos, primeR:=prR, bigR:=big,
    formR:=formR, modR:=modR, tags:=?_, numpos:=by decide, denpos:=by decide,
    prime:=fun p hp => pr p (mem_sdiff.mp hp).1, above:=?_, exc:=?_, bal:=bal, abundance:=?_ }⟩
  · intro p hp
    change p∈[3,3,3,367] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl|rfl <;> norm_num
  · intro p hp
    have incl := (mem_sdiff.mp hp).1
    have ⟨pp,ne⟩ := pr p incl
    have : p≠3 := fun eq => no3 (eq ▸ incl)
    have := pp.two_le
    omega
  · intro p hp
    have ⟨incl,exc⟩ := mem_sdiff.mp hp
    simp [known] at exc
    exact ⟨exc.2.1,exc.2.2.1,exc.2.2.2.1,exc.2.2.2.2,fun eq => no5503 (eq ▸ incl)⟩
  · rw [prod_ratio (fun p hp => (pr p (mem_sdiff.mp hp).1).1.pos),
      ratio_eq (by positivity : 0<2^a),ratio_eq prR.pos]
    simp only [first,mul_frac]
    rw [←prod_sdiff req (f:=fun p : ℕ => p+1),←prod_sdiff req (f:=fun p : ℕ => p),
      known_succ maxR,prod_known _ maxR,pow_succ] at eqn
    have cross : 243*(2^a*R*(23*31*61*367)*(∏ p∈Q,p)) =
        ((2^a+1)*(R+1)*(24*32*62*368)*(∏ p∈Q,(p+1)))*122 := by
      dsimp only [Q]
      linarith only [eqn]
    have den : 0<2^a*R*(23*31*61*367)*(∏ p∈Q,p) := by
      have rp : 0<R := prR.pos
      have : 0<∏ p∈Q,p := prod_pos (fun p hp => (pr p (mem_sdiff.mp hp).1).1.pos)
      positivity
    exact le_antisymm ((frac_le (by decide) den).mpr cross.le)
      ((frac_le den (by decide)).mpr cross.ge)

end Fixed243Start
