import Cofactors

namespace WindowClasses
open Nat Finset

/-- If the least representative lies above the window, every row is stable. -/
theorem stable {p t u r k : ℕ} (pp : p.Prime) (hr : r<p^t) (kr : k<r) :
    ((p^t*u+r).descFactorial (k+1)).factorization p=(r.descFactorial (k+1)).factorization p := by
  by_cases cz : u=0
  · simp [cz]
  · rw [WindowDemand.demand _ _ _ pp (by omega),WindowDemand.demand _ _ _ pp kr]
    apply sum_congr rfl
    intro i im
    have ik:=mem_range.mp im
    have ir : i<r := by omega
    simpa only [Nat.sub_eq_zero_of_le ir.le,add_zero] using
      WindowDemand.offset (t:=t) pp (Nat.pos_of_ne_zero cz) hr (ir.trans hr) ir.ne

/-- Every residue hitting a window row has failures of arbitrarily large size. -/
theorem unstable {p t r k : ℕ} (pp : p.Prime) (hr : r<p^t) (rk : r≤k) (bound : ℕ) :
    ∃ n : ℕ,bound<n ∧ k<n ∧ n%p^t=r ∧
      (centralBinom n).factorization p < (n.descFactorial (k+1)).factorization p := by
  let : Fact p.Prime := ⟨pp⟩
  let J:=bound+k+t+2*r+padicValNat p (centralBinom 1)+padicValNat p (centralBinom r)+1
  let n:=p^J+r
  have jt : t≤J := by dsimp [J];omega
  have height := (Nat.lt_two_pow_self (n:=J)).trans_le (Nat.pow_le_pow_left pp.two_le J)
  have size : 2*r<p^J := by dsimp [J] at height ⊢;omega
  have kn : k<n := by
    have h : k≤J := by dsimp [J];omega
    dsimp [n];omega
  have bn : bound<n := by
    have h : bound≤J := by dsimp [J];omega
    dsimp [n];omega
  have div := pow_dvd_pow p jt
  have modn : n%p^t=r := by
    dsimp [n]
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd div,zero_add,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hr]
  have lift : padicValNat p (centralBinom n)=padicValNat p (centralBinom 1)+padicValNat p (centralBinom r) := by
    simpa only [mul_one] using (WindowBlocks.no_boundary (u:=1) size)
  have demand := WindowDemand.demand _ _ p pp kn
  have share : padicValNat p (n-r) ≤ ∑ i∈range (k+1),padicValNat p (n-i) :=
    single_le_sum (f:=fun i => padicValNat p (n-i)) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have eqn : n-r=p^J := by dsimp [n];omega
  rw [eqn,padicValNat.pow,padicValNat.self pp.one_lt,mul_one] at share
  refine ⟨n,bn,kn,modn,?_⟩
  rw [Nat.factorization_def _ pp,lift,demand]
  dsimp [J] at share
  omega

/-- The least representative gives an exact criterion for an entire residue class. -/
theorem all_iff {p t r k d : ℕ} (pp : p.Prime) (hr : r<p^t) :
    (∀ n : ℕ,k<n → n%p^t=r →
      (n.descFactorial (k+1)).factorization p+d≤(centralBinom n).factorization p) ↔
    k<r ∧ (r.descFactorial (k+1)).factorization p+d≤(centralBinom r).factorization p := by
  let : Fact p.Prime := ⟨pp⟩
  constructor
  · intro every
    have kr : k<r := by
      by_contra! rk
      obtain ⟨n,_,kn,nr,bad⟩:=unstable pp hr rk 0
      have good:=every n kn nr
      omega
    exact ⟨kr,every r kr (Nat.mod_eq_of_lt hr)⟩
  · rintro ⟨kr,good⟩ n kn nr
    let u:=n/p^t
    have eqn : n=p^t*u+r := by simpa [u,nr] using (Nat.div_add_mod n (p^t)).symm
    rw [eqn,stable pp hr kr,Nat.factorization_def (centralBinom _) pp]
    rw [Nat.factorization_def (centralBinom r) pp] at good
    by_cases c : 2*r<p^t
    · rw [WindowBlocks.no_boundary c];omega
    · rw [WindowBlocks.boundary hr (Nat.le_of_not_gt c)];omega

#print axioms all_iff
end WindowClasses
