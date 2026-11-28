import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
namespace Coupon
open Finset

private def bin (r : ℕ) (f : ℕ → ℚ) : ℚ := ∑ t ∈ range (r+1), (r.choose t : ℚ)*f t

private lemma pascal (r : ℕ) (f : ℕ → ℚ) : bin (r+1) f =
    bin r f + bin r (fun t => f (t+1)) := by
  have extn : bin r f = ∑ t ∈ range (r+1+1), (r.choose t : ℚ)*f t := by
    rw [sum_range_succ]
    simp [bin]
  unfold bin at ⊢
  change _ = bin r f + _
  rw [extn,sum_range_succ' (fun t => ((r+1).choose t:ℚ)*f t),
    sum_range_succ' (fun t => (r.choose t:ℚ)*f t)]
  simp only [Nat.choose_succ_succ',Nat.cast_add,add_mul,sum_add_distrib,Nat.choose_zero_right,
    Nat.cast_one,one_mul]
  abel

private def moment (r : ℕ) (z a b : ℚ) : ℚ :=
  bin r (fun t => z^t*(a+t)*(b+t))

private lemma moment_succ (r : ℕ) (z a b : ℚ) :
    moment (r+1) z a b = moment r z a b + z*moment r z (a+1) (b+1) := by
  unfold moment
  rw [pascal]
  congr 1
  simp only [bin, mul_sum]
  apply sum_congr rfl
  intro t _
  push_cast
  rw [pow_succ]
  ring

/-- A second moment of the signed binomial distribution, without division.
It also covers r=0, r=1 and z=−1. -/
theorem second_moment (r : ℕ) (z a b : ℚ) :
    (1+z)^2*moment r z a b = (1+z)^r*
     (a*b*(1+z)^2 + (a+b+1)*r*z*(1+z)+(r:ℚ)*(r-1)*z^2) := by
  induction r generalizing a b with
  | zero => simp [moment,bin]
            ring
  | succ r ih =>
    rw [moment_succ,mul_add,show (1+z)^2*(z*moment r z (a+1) (b+1)) =
      z*((1+z)^2*moment r z (a+1) (b+1)) by ring,ih,ih,pow_succ]
    push_cast
    ring



private lemma reflected (n : ℕ) (F : ℕ → ℕ → ℚ) :
    (∑ i ∈ range (n+1), F (n-i) i) = ∑ j ∈ range (n+1), F j (n-j) := by
  rw [← sum_range_reflect (fun j => F j (n-j)) (n+1)]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  simp only [Nat.add_one_sub_one]
  rw [Nat.sub_sub_self (by omega : j≤n)]

private lemma triangle (F : ℕ → ℕ → ℚ) (n : ℕ) :
    (∑ s ∈ range (n+1), ∑ i ∈ range (s+1), F (s-i) i) =
    ∑ j ∈ range (n+1), ∑ i ∈ range (n-j+1), F j i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,reflected,sum_range_succ (fun j => F j (n+1-j)),
      sum_range_succ (fun j => ∑ i ∈ range (n+1-j+1), F j i)]
    simp only [Nat.sub_self,zero_add,sum_range_one]
    rw [← add_assoc,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show n+1-j=n-j+1 by omega,sum_range_succ (fun i => F j i) (n-j+1)]



private lemma stationary (r : ℕ) (hr : 0<r) (z a b : ℚ) (hy : 1+z≠0)
    (h : a*(1+z)+(r:ℚ)*z=0) :
    moment r z a b = -a*(1+z)^(r-1) := by
  have inner : a*b*(1+z)^2+(a+b+1)*r*z*(1+z)+(r:ℚ)*(r-1)*z^2 =
      -a*(1+z) := by
    linear_combination (b*(1+z)+r*z+1)*h
  apply mul_left_cancel₀ (pow_ne_zero 2 hy)
  rw [second_moment,inner]
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [Nat.add_one_sub_one,pow_succ]
  ring


private lemma positive_sum (n : ℕ) (f : ℕ → ℚ) (h : f 0=0) :
    ∑ s ∈ Icc 1 n, f s = ∑ s ∈ range (n+1), f s := by
  have e : range (n+1) = insert 0 (Icc 1 n) := by
    ext s
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [e,sum_insert (by simp),h,zero_add]

private def factor (n u j : ℕ) : ℚ := (n.choose j:ℚ)*((j:ℚ)/n)^(j+u)/n
private def term (n u j t : ℕ) : ℚ :=
  factor n u j * ((n-j).choose t:ℚ)*(-((j:ℚ)/n))^t*((j:ℚ)+t)*((j:ℚ)+t+(u+1))

private lemma expand_summand (n u s i : ℕ) (hi : i≤s) :
    ((s:ℚ)+(u+1))*(n.choose s:ℚ)*
      ((-1:ℚ)^i*(s.choose i:ℚ)*(((s-i:ℕ):ℚ)/n)^(s+u))*(s:ℚ)/n =
    term n u (s-i) i := by
  have ch := Nat.choose_mul (n:=n) (k:=s) (s:=s-i) (Nat.sub_le _ _)
  rw [Nat.choose_symm hi, Nat.sub_sub_self hi] at ch
  have chq : (n.choose s:ℚ)*(s.choose i:ℚ) =
      (n.choose (s-i):ℚ)*((n-(s-i)).choose i:ℚ) := by exact_mod_cast ch
  let x : ℚ := ((s-i:ℕ):ℚ)/n
  have power : x^(s+u) = x^(s-i+u)*x^i := by rw [← pow_add]; congr 1; omega
  have hs : ((s-i:ℕ):ℚ)+(i:ℚ) = s := by exact_mod_cast Nat.sub_add_cancel hi
  change ((s:ℚ)+(u+1))*(n.choose s:ℚ)*((-1:ℚ)^i*(s.choose i:ℚ)*x^(s+u))*s/n =
    (n.choose (s-i):ℚ)*x^(s-i+u)/n*((n-(s-i)).choose i:ℚ)*(-x)^i*
      (((s-i:ℕ):ℚ)+i)*(((s-i:ℕ):ℚ)+i+(u+1))
  rw [power,hs,neg_eq_neg_one_mul x,mul_pow]
  linear_combination (((s:ℚ)+(u+1))*(-1:ℚ)^i*x^(s-i+u)*x^i*s/n)*chq

private lemma row_factor (n u j : ℕ) :
    (∑ t ∈ range (n-j+1), term n u j t) =
    factor n u j * moment (n-j) (-((j:ℚ)/n)) j (j+(u+1)) := by
  unfold moment bin term
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  ring

private lemma row_last (n u : ℕ) (hn : 0<n) :
    (∑ t ∈ range (n-n+1), term n u n t) = (n:ℚ)+(u+1) := by
  have nz : (n:ℚ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [term,factor,nz]

private lemma row_other (n u j : ℕ) (hj : j<n) :
    (∑ t ∈ range (n-j+1), term n u j t) =
    -((n-j:ℕ):ℚ)^(n-j-1)*(n.choose (n-j):ℚ)*(j:ℚ)^(j+u+1)/(n:ℚ)^(n+u) := by
  let x : ℚ := (j:ℚ)/n
  let k := n-j
  have hn : (n:ℚ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hk : 0<k := Nat.sub_pos_of_lt hj
  have c : (k:ℚ) = (n:ℚ)-j := Nat.cast_sub hj.le
  have y : 1+(-x) = (k:ℚ)/n := by dsimp [x]; rw [c]; field_simp; ring
  have hne : 1+(-x)≠0 := by rw [y]; exact div_ne_zero (Nat.cast_ne_zero.mpr hk.ne') hn
  have stat : (j:ℚ)*(1+(-x))+(k:ℚ)*(-x)=0 := by rw [y]; dsimp [x]; ring
  rw [row_factor,stationary k hk (-x) j (j+(u+1)) hne stat,y]
  unfold factor
  rw [Nat.choose_symm hj.le]
  change _ = -(k:ℚ)^(k-1)*(n.choose j:ℚ)*(j:ℚ)^(j+u+1)/(n:ℚ)^(n+u)
  rw [show n+u = (j+u)+(k-1)+1 by dsimp [k]; omega]
  simp only [pow_succ, pow_add,div_pow]
  ring



/-- The coupon-collecting identity from MathOverflow 128291. -/
theorem coupon_identity : ∀ n m : ℕ, 1≤n → 1≤m →
    (∑ s ∈ Finset.Icc 1 n, ((s:ℚ)+m)*(n.choose s : ℚ)*
      (∑ i ∈ Finset.range (s+1), (-1:ℚ)^i*(s.choose i : ℚ)*
        (((s-i:ℕ):ℚ)/n)^(s+m-1))*(s:ℚ)/n) =
    (n:ℚ)+m - ∑ k ∈ Finset.Icc 1 n,
      (k:ℚ)^(k-1)*(n.choose k : ℚ)*((n-k:ℕ):ℚ)^(n+m-k)/(n:ℚ)^(n+m-1) := by
  intro n m hn hm
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  let f (s : ℕ) : ℚ := ((s:ℚ)+(u+1))*(n.choose s:ℚ)*
    (∑ i ∈ range (s+1), (-1:ℚ)^i*(s.choose i:ℚ)*(((s-i:ℕ):ℚ)/n)^(s+u))*s/n
  let g (k : ℕ) : ℚ := (k:ℚ)^(k-1)*(n.choose k:ℚ)*((n-k:ℕ):ℚ)^(n+(u+1)-k)/(n:ℚ)^(n+u)
  have f0 : f 0=0 := by simp [f]
  have outer (s) : f s = ∑ i ∈ range (s+1), term n u (s-i) i := by
    dsimp [f]
    rw [mul_sum,sum_mul,Finset.sum_div]
    apply sum_congr rfl
    intro i hi
    exact expand_summand n u s i (by have := mem_range.mp hi; omega)
  have neg_rows : ∑ j ∈ range n, (∑ t ∈ range (n-j+1), term n u j t) =
      -(∑ k ∈ Icc 1 n, g k) := by
    have rows : (∑ j ∈ range n, ∑ t ∈ range (n-j+1), term n u j t) =
        ∑ j ∈ range n, -(g (n-j)) := by
      apply sum_congr rfl
      intro j hj
      have h := mem_range.mp hj
      rw [row_other n u j h]
      simp only [g,Nat.sub_sub_self h.le,show n+(u+1)-(n-j) = j+u+1 by omega]
      ring
    rw [rows,sum_neg_distrib]
    congr 1
    have reindex : ∑ j ∈ range n, g (n-j) = ∑ j ∈ range n, g (j+1) := by
      rw [← sum_range_reflect (fun j => g (j+1)) n]
      apply sum_congr rfl
      intro j hj
      congr 1
      have := mem_range.mp hj
      omega
    rw [reindex]
    have e : range (n+1) = insert 0 (Icc 1 n) := by
      ext j
      simp only [mem_range,mem_insert,mem_Icc]
      omega
    have hshift := sum_range_succ' g n
    rw [e,sum_insert (by simp)] at hshift
    linarith
  have out : (∑ s ∈ Icc 1 n, f s) = (n:ℚ)+(u+1)-∑ k ∈ Icc 1 n, g k := by
    calc _ = ∑ s ∈ range (n+1), ∑ i ∈ range (s+1), term n u (s-i) i := by
            rw [positive_sum n f f0]; exact sum_congr rfl fun s _ => outer s
         _ = ∑ j ∈ range (n+1), ∑ t ∈ range (n-j+1), term n u j t := triangle (term n u) n
         _ = _ := by rw [sum_range_succ,neg_rows,row_last n u (by omega)]; ring
  simpa only [Nat.cast_succ,Nat.add_succ,Nat.succ_sub_one,f,g] using out


end Coupon
#print axioms Coupon.coupon_identity
