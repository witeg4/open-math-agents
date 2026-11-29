import Fixed243Terminals
import Fixed243Initial

/-! The full cutoff bound for an unexamined simple-prime support. -/
namespace Fixed243Tail
open Finset Fixed243Initial Fixed243Potential Fixed243Mass Fixed243Terminals

theorem label_cost {xs : List ℕ} (L : ℕ) (pr : ∀ p∈xs,p.Prime) :
    weight (w L) xs.prod ≤ cap L ^ xs.length := by
  induction xs with
  | nil => simp [weight]
  | cons p ps ih =>
    have pp := pr p (by simp)
    have tail : ∀ r∈ps,r.Prime := fun r h => pr _ (by simp [h])
    have pos : ps.prod≠0 := List.prod_ne_zero (fun hr => (tail 0 hr).ne_zero rfl)
    rw [List.prod_cons,weight_mul _ pp.ne_zero pos,weight_prime _ pp,List.length_cons,pow_succ]
    rw [mul_comm (cap L ^ ps.length)]
    exact mul_le_mul' (min_le_right ..) (ih tail)

theorem small_shift {p : ℕ} (pr : p.Prime) (odd : p≠2) : 2*shift p≤p+1 := by
  have even : 2∣p+1 := by obtain ⟨j,hj⟩ := pr.odd_of_ne_two odd; exact ⟨j+1,by omega⟩
  have vb := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have low : 2≤2^((p+1).factorization 2) := by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤(p+1).factorization 2 from vb)
  have decomp := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  change 2^((p+1).factorization 2)*shift p=p+1 at decomp
  exact decomp ▸ Nat.mul_le_mul_right (shift p) low

theorem total {tags : List ℕ} {Q : Finset ℕ} {L k : ℕ} (form : L=2^k) (size : 3≤L)
    (prtags : ∀ p∈tags,p.Prime) (pr : ∀ p∈Q,p.Prime ∧ p≠2) (large : ∀ p∈Q,L≤p)
    (bal : (∏ p∈Q,shift p)∣tags.prod*(∏ p∈Q,p)) :
    (∏ p∈Q,ratio p) ≤ (cap L)^tags.length * geom L := by
  classical
  let T:=Q.filter (fun p => shift p=1)
  have price := Fixed243Mass.residual (W:=tags.prod) (S:=Q) (d:=shift) (A:=ratio) (w:=w L) (E:=fun p => if shift p=1 then cap p else 1)
    (one_w L) (List.prod_ne_zero (fun hp => (prtags 0 hp).ne_zero rfl))
    (fun p hp => (pr p hp).1) (fun p _ => (Nat.ordCompl_pos 2 (by omega : p+1≠0)).ne')
    bal (fun p hp => local_bound (by omega : 2≤L) (large p hp)
      (Nat.ordCompl_pos 2 (by omega : p+1≠0)).ne' (small_shift (pr p hp).1 (pr p hp).2))
  have tcost : (∏ p∈T,cap p)≤geom L := by
    apply Fixed243Terminals.bound form size _ (fun p h => large p (mem_filter.mp h).1)
    intro p hp
    have term : shift p=1 := (mem_filter.mp hp).2
    have eqn := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
    change 2^((p+1).factorization 2)*shift p=p+1 at eqn
    exact ⟨(p+1).factorization 2,by simpa [term] using eqn.symm⟩
  have ep : (∏ p∈Q,if shift p=1 then cap p else 1) = ∏ p∈T,cap p := by
    unfold T
    rw [Finset.prod_filter]
  rw [ep] at price
  exact price.trans (mul_le_mul' (label_cost L prtags) tcost)

#print axioms total
end Fixed243Tail
