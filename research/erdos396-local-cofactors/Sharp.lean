import Mathlib

namespace WindowSharp
open Nat Finset

theorem upper {p u m : ℕ} (pp : p.Prime) (up : 0<u)
    (pay : m≤padicValNat p (centralBinom u)) : p^m ≤ 2*u := by
  rw [←Nat.factorization_def _ pp,Nat.centralBinom_eq_two_mul_choose] at pay
  exact Nat.pow_le_of_le_log (by omega : 2*u≠0) (pay.trans Nat.factorization_choose_le_log)

/-- The integer (p^m+1)/2 is the smallest positive cofactor that pays m carries
at an odd prime p. Every one of its first m digit positions carries. -/
theorem minimum {p m : ℕ} (pp : p.Prime) (odd : Odd p) :
    let u:=(p^m+1)/2
    (2*u=p^m+1) ∧ padicValNat p (centralBinom u)=m ∧
      ∀ v : ℕ,0<v → m≤padicValNat p (centralBinom v) → u≤v := by
  let : Fact p.Prime := ⟨pp⟩
  let u:=(p^m+1)/2
  obtain ⟨w,hw⟩ := (odd.pow (n:=m) : Odd (p^m))
  have dbl : 2*u=p^m+1 := by dsimp [u];omega
  change 2*u=p^m+1 ∧ padicValNat p (centralBinom u)=m ∧ ∀ v, 0<v → m≤padicValNat p (centralBinom v) → u≤v
  refine ⟨dbl,?_,?_⟩
  · have lower : m≤padicValNat p (centralBinom u) := by
      rw [Nat.centralBinom_eq_two_mul_choose,padicValNat_choose (by omega : u≤2*u)
        (lt_of_le_of_lt (Nat.log_le_self p (2*u)) (Nat.lt_succ_self _))]
      have inc : Ico 1 (m+1) ⊆ (Ico 1 (2*u+1)).filter
          (fun j => p^j≤u%p^j+(2*u-u)%p^j) := by
        intro j jm
        obtain ⟨jp,jm'⟩:=mem_Ico.mp jm
        have div := pow_dvd_pow p (by omega : j ≤ m)
        have cap := Nat.le_of_dvd (pow_pos pp.pos m) div
        have big := (Nat.lt_two_pow_self (n:=j)).trans_le (Nat.pow_le_pow_left pp.two_le j)
        have gt : 1<p^j := by omega
        have residue : (2*u)%(p^j)=1 := by
          rw [dbl,Nat.add_mod,Nat.mod_eq_zero_of_dvd div,zero_add,
            Nat.mod_eq_of_lt gt,Nat.mod_eq_of_lt gt]
        have double : (2*(u%p^j))%(p^j)=1 := by
          simpa only [two_mul,Nat.add_mod_mod,Nat.mod_add_mod] using
            (show ((u%p^j)+(u%p^j))%(p^j)=1 by rw [←Nat.add_mod,←two_mul,residue])
        refine mem_filter.mpr ⟨mem_Ico.mpr ⟨jp,by omega⟩,?_⟩
        rw [show 2*u-u=u by omega]
        by_contra! no
        rw [Nat.mod_eq_of_lt (by omega : 2*(u%p^j)<p^j)] at double
        omega
      have z:=card_le_card inc
      simpa only [Nat.card_Ico,Nat.add_sub_cancel] using z
    apply le_antisymm _ lower
    by_contra! no
    have lim:=upper pp (by omega : 0<u) (Nat.succ_le_of_lt no)
    rw [pow_succ] at lim
    have p3 : 3≤p := by have := pp.two_le;obtain ⟨z,hz⟩:=odd;omega
    have scale:=Nat.mul_le_mul_left (p^m) p3
    have pos:=pow_pos pp.pos m
    omega
  · intro v vp pay
    have cap:=upper pp vp pay
    omega

end WindowSharp
