import OMAStatements.S_mo_348186
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# A sum of at least two consecutive positive like powers has an odd factor
Credit: @witeg4. Problem posed by Pruthviraj, https://mathoverflow.net/q/348186.
Related modular restrictions, even-block sums and the reflection argument were
discussed by Andrea Marino, Luca Vantaggio, and Gerhard Paseman in the linked
threads. See https://math.stackexchange.com/questions/3369713 .
The last step adjoins or removes one even endpoint after bounding the odd
length by a Mersenne number via Fermat's little theorem.
-/
open scoped BigOperators
open Finset
namespace ConsecutivePowers


private lemma obstruct {d s t : ℕ} (hd : 1 < d) (ho : Odd d)
    (hs : ((2 * s : ℕ) : ZMod d) = 0) : s ≠ 2 ^ t := by
  intro h
  have hdiv := (ZMod.natCast_eq_zero_iff (2 * s) d).mp hs
  rw [h, ← pow_succ'] at hdiv
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  cases k with
  | zero => simp_all
  | succ k =>
    obtain ⟨j, hj⟩ := ho
    rw [pow_succ] at hk
    omega

private lemma sum_range_mod (u : ℕ) (f : ZMod (u+1) → ZMod (u+1)) :
    ∑ i ∈ Finset.range (u+1), f i = ∑ x : ZMod (u+1), f x := by
  rw [← Fin.sum_univ_eq_sum_range]
  conv_rhs => rw [← (ZMod.finEquiv (u+1)).toEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact ZMod.natCast_zmod_val (n := u+1) i

theorem odd_exponent (n u m t : ℕ) (hn : 0 < n) (hu : 0 < u) (hm : Odd m) :
    (∑ i ∈ Finset.range (u + 1), (n + i) ^ m) ≠ 2 ^ t := by
  rcases Nat.even_or_odd u with he | ho
  · apply obstruct (d := u+1) (by omega) (by obtain ⟨j, hj⟩ := he; exact ⟨j, by omega⟩)
    push_cast
    rw [sum_range_mod u (fun i => ((n : ZMod (u+1)) + i) ^ m)]
    have shift := Equiv.sum_comp (Equiv.addLeft (n : ZMod (u+1))) (fun i => i ^ m)
    change (∑ i : ZMod (u+1), ((n : ZMod (u+1)) + i) ^ m) = _ at shift
    rw [shift]
    have flip := Equiv.sum_comp (Equiv.neg (ZMod (u+1))) (fun i => i ^ m)
    change (∑ i : ZMod (u+1), (-i) ^ m) = _ at flip
    simp only [hm.neg_pow, Finset.sum_neg_distrib] at flip
    linear_combination -flip
  · let d := 2*n + u
    apply obstruct (d := d) (by dsimp [d]; omega) (by
      obtain ⟨j, hj⟩ := ho
      exact ⟨n+j, by dsimp [d]; omega⟩)
    push_cast
    let f := fun i : ℕ => ((n : ZMod d) + i) ^ m
    have reflection := Finset.sum_range_reflect f (u+1)
    have paired : (∑ i ∈ Finset.range (u+1), f (u+1-1-i)) =
        -(∑ i ∈ Finset.range (u+1), f i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ u := by simpa using Finset.mem_range.mp hi
      have hz : (2 : ZMod d)*n + u = 0 := by
        calc
          _ = ((2*n + u : ℕ) : ZMod d) := by simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          _ = 0 := ZMod.natCast_self d
      have hpair : (n : ZMod d) + ((u+1-1-i : ℕ) : ZMod d) = -((n : ZMod d)+i) := by
        simp only [Nat.add_sub_cancel, Nat.cast_sub hi']
        linear_combination hz
      simp only [f, hpair, hm.neg_pow]
    change 2 * (∑ i ∈ Finset.range (u+1), f i) = 0
    linear_combination paired - reflection

private lemma shift_square (x d : ℕ) (hd : Even d) :
    (x+d)^2 ≡ x^2 [MOD 2*d] := by
  obtain ⟨a,ha⟩ := hd
  rw [show (x+d)^2 = x^2 + (x+a)*(2*d) by rw [ha]; ring]
  exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)

private lemma pair_parity (x m : ℕ) (hm : 0 < m) :
    x^m + (x+1)^m ≡ 1 [MOD 2] := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · have h0 : x ≡ 0 [MOD 2] := hx
    have h1 : x+1 ≡ 1 [MOD 2] := by simpa using h0.add_right 1
    simpa [zero_pow hm.ne'] using (h0.pow m).add (h1.pow m)
  · have h1 : x ≡ 1 [MOD 2] := hx
    have h0 : x+1 ≡ 0 [MOD 2] := (h1.add_right 1).trans (by decide)
    simpa [zero_pow hm.ne'] using (h1.pow m).add (h0.pow m)

/-- A complete block of length 2^(k+1) has residue 2^k for any positive even exponent. -/
theorem even_block (k a m : ℕ) (hm : 0<m) (he : Even m) :
    (∑ i ∈ Finset.range (2^(k+1)), (a+i)^m) ≡ 2^k [MOD 2^(k+1)] := by
  induction k with
  | zero => simpa [Finset.sum_range_succ] using pair_parity a m hm
  | succ k ih =>
    let d := 2^(k+1)
    have hd : Even d := ⟨2^k, by dsimp [d]; rw [pow_succ]; omega⟩
    have hs (i : ℕ) : (a+(d+i))^m ≡ (a+i)^m [MOD 2*d] := by
      obtain ⟨j,hj⟩ := he
      rw [show m=2*j by omega, pow_mul, pow_mul, show a+(d+i) = (a+i)+d by omega]
      exact (shift_square _ _ hd).pow j
    have hsum := Nat.ModEq.sum (s := Finset.range d) (fun i _ => hs i)
    have hh : (∑ i ∈ Finset.range d, (a+i)^m) ≡ 2^k [MOD d] := ih
    change (∑ i ∈ Finset.range (2^(k+1+1)), (a+i)^m) ≡ d [MOD 2^(k+1+1)]
    rw [show 2^(k+1+1)=d+d by dsimp [d]; rw [pow_succ _ (k+1)]; omega,
      Finset.sum_range_add]
    have h2 := hh.mul_left' 2
    change 2 * (∑ i ∈ Finset.range d, (a+i)^m) ≡ 2*2^k [MOD 2*d] at h2
    rw [show d+d = 2*d by omega]
    apply ((Nat.ModEq.refl _).add hsum).trans
    simpa only [two_mul, show 2^k+2^k=d by dsimp [d]; rw [pow_succ]; omega] using h2

theorem even_blocks (k b a m : ℕ) (hm : 0<m) (he : Even m) :
    (∑ i ∈ Finset.range (2^(k+1)*b), (a+i)^m) ≡ 2^k*b [MOD 2^(k+1)] := by
  induction b with
  | zero => simp [Nat.ModEq]
  | succ b ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Finset.sum_range_add]
    have h := even_block k (a+2^(k+1)*b) m hm he
    simpa only [Nat.add_assoc] using ih.add h

/-- Sums of positive even powers over an even number of consecutive positive
integers cannot be powers of two. -/
theorem even_length {L a m : ℕ} (hL : 0 < L) (hLE : Even L) (ha : 0<a)
    (hm : 0<m) (he : Even m) (t : ℕ) :
    (∑ i ∈ Finset.range L, (a+i)^m) ≠ 2^t := by
  obtain ⟨s,b,hb,hs⟩ := Nat.exists_eq_two_pow_mul_odd hL.ne'
  cases s with
  | zero =>
    simp at hs
    obtain ⟨i,hi⟩ := hLE
    obtain ⟨j,hj⟩ := hb
    omega
  | succ k =>
    rw [hs]
    intro eq
    have h := even_blocks k b a m hm he
    rw [eq] at h
    let q := 2^k
    have hq : 0<q := Nat.two_pow_pos k
    have d : 2^(k+1) = 2*q := by dsimp [q]; rw [pow_succ, Nat.mul_comm]
    rw [d] at h
    change 2^t ≡ q*b [MOD 2*q] at h
    obtain ⟨j,hj⟩ := hb
    have hres : q*b ≡ q [MOD 2*q] := by
      rw [show q*b=q+j*(2*q) by rw [hj]; ring]
      exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
    have hh := h.trans hres
    by_cases ht : k+1 ≤ t
    · have div : 2*q ∣ 2^t := d ▸ pow_dvd_pow 2 ht
      have divq := Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr div))
      have := Nat.le_of_dvd hq divq
      omega
    · have hp : 2^t ≤ q := Nat.pow_le_pow_right (by decide) (by omega : t ≤ k)
      have hcount : 2^(k+1)*b ≤ ∑ i ∈ Finset.range (2^(k+1)*b), (a+i)^m := by
        simpa using (Finset.sum_le_sum (s := Finset.range (2^(k+1)*b)) (f := fun _ => 1)
          (g := fun i => (a+i)^m) (fun i _ => Nat.one_le_pow _ _ (by omega)))
      have hbpos : 0 < b := by omega
      have hsize := Nat.mul_le_mul_left (2*q) hbpos
      rw [eq, d] at hcount
      simp at hsize
      omega

private lemma complete_residues (p : ℕ) [NeZero p] (f : ZMod p → ZMod p) :
    ∑ i ∈ range p, f i = ∑ x : ZMod p, f x := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  rw [← Fin.sum_univ_eq_sum_range]
  conv_rhs => rw [← (ZMod.finEquiv (q+1)).toEquiv.sum_comp]
  apply sum_congr rfl
  intro i _
  congr 1
  exact ZMod.natCast_zmod_val (n := q+1) i

private lemma positive_power_sum (p m : ℕ) [Fact p.Prime] (hm : m ≠ 0) :
    (∑ x : ZMod p, x^m) = if p-1 ∣ m then -1 else 0 := by
  classical
  let K := ZMod p
  let emb : Kˣ ↪ K := ⟨fun x => x, Units.val_injective⟩
  have hmap : univ.map emb = univ \ {(0 : K)} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, emb] using! isUnit_iff_ne_zero
  calc
    ∑ x : K, x^m = ∑ x ∈ univ \ {(0 : K)}, x^m := by
      rw [← sum_sdiff ({0} : Finset K).subset_univ, sum_singleton, zero_pow hm, add_zero]
    _ = ∑ x : Kˣ, (x:K)^m := by simp [emb, ← hmap, univ.sum_map emb]
    _ = _ := by simpa [K, ZMod.card] using FiniteField.sum_pow_units K m

/-- The exact residue modulo p of a sum taken over b complete blocks. -/
theorem prime_blocks (p m b a : ℕ) (hp : p.Prime) (hm : 0<m) :
    ((∑ i ∈ range (p*b), (a+i)^m : ℕ) : ZMod p) =
      (b : ZMod p) * (if p-1 ∣ m then -1 else 0) := by
  let : Fact p.Prime := ⟨hp⟩
  have one (s : ℕ) : (∑ i ∈ range p, ((s : ZMod p)+i)^m) =
      if p-1 ∣ m then -1 else 0 := calc
    _ = ∑ x : ZMod p, ((s : ZMod p)+x)^m :=
      complete_residues p (fun x => ((s : ZMod p)+x)^m)
    _ = ∑ x : ZMod p, x^m := Equiv.sum_comp (Equiv.addLeft (s : ZMod p)) (fun x => x^m)
    _ = _ := positive_power_sum p m hm.ne'
  push_cast
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    push_cast
    simp only [ZMod.natCast_self, zero_mul, zero_add, one, add_mul, one_mul]

/-- For an odd prime divisor p of the length, a sum equal to a power of two
requires p-1 to divide the exponent, and p² cannot divide the length. -/
theorem prime_restriction {p m L a t : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hm : 0<m)
    (hL : p ∣ L) (eq : ∑ i ∈ range L, (a+i)^m = 2^t) :
    (p-1) ∣ m ∧ ¬ p^2 ∣ L := by
  let : Fact p.Prime := ⟨hp⟩
  have nz : ((2^t : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => h2 (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two |>.mp (hp.dvd_of_dvd_pow h))
  obtain ⟨b,rfl⟩ := hL
  have hr := prime_blocks p m b a hp hm
  rw [eq] at hr
  constructor
  · by_contra h
    exact nz (by simpa [h] using hr)
  · rintro ⟨c,hc⟩
    rw [pow_two, Nat.mul_assoc] at hc
    have hb : b = p*c := Nat.eq_of_mul_eq_mul_left hp.pos hc
    exact nz (by simpa [hb] using hr)

theorem length_divides {B m L a t : ℕ} (hB : 0 < B) (hL : Odd L) (hm : 0<m)
    (eq : ∑ i ∈ range L, (a+i)^m = 2^t)
    (cover : ∀ p, p.Prime → p ≠ 2 → (p-1) ∣ m → p ∣ B) : L ∣ B := by
  have ntwo : ¬ 2 ∣ L := by obtain ⟨x,hx⟩ := hL; omega
  have sq : Squarefree L := Nat.squarefree_iff_prime_squarefree.mpr fun p hp h => by
    have hd : p ∣ L := dvd_trans (dvd_mul_right p p) h
    have hn : p ≠ 2 := by rintro rfl; exact ntwo hd
    exact (prime_restriction hp hn hm hd eq).2 (by simpa [pow_two] using h)
  rw [← Nat.prod_primeFactors_of_squarefree sq, Nat.prod_primeFactors_dvd_iff hB.ne']
  intro q hq
  obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hq
  have hn : q ≠ 2 := by rintro rfl; exact ntwo hd
  exact Nat.mem_primeFactors.mpr ⟨hq',cover q hq' hn (prime_restriction hq' hn hm hd eq).1,hB.ne'⟩

/-- For a possible solution with odd length, all its (distinct) prime divisors
divide the same Mersenne number by Fermat's little theorem. -/
theorem length_dvd_mersenne {L a m t : ℕ} (hl : Odd L) (hm : 0<m)
    (h : ∑ i ∈ range L, (a+i)^m = 2^t) : L ∣ 2^m-1 := by
  have hpow : 2 ≤ 2^m := calc
    2 = 2^1 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hm
  apply length_divides (by omega) hl hm h
  intro p hp hp2 hd
  obtain ⟨j,hj⟩ := hd
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp
    ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
  have hh : 2^m ≡ 1 [MOD p] := by
    rw [hj,pow_mul]; simpa using hf.pow j
  exact hh.symm.dvd'

/-- For even positive length at most 2^m, the sum cannot vanish modulo 2^m. -/
theorem short_even_block {L m : ℕ} (a : ℕ) (hL : 0<L) (heL : Even L)
    (hm : 0<m) (he : Even m) (hle : L ≤ 2^m) :
    ¬ 2^m ∣ (∑ i ∈ range L, (a+i)^m) := by
  obtain ⟨s,b,hb,hs⟩ := Nat.exists_eq_two_pow_mul_odd hL.ne'
  cases s with
  | zero =>
    simp at hs
    obtain ⟨i,hi⟩ := heL
    obtain ⟨j,hj⟩ := hb
    omega
  | succ k =>
    subst L
    have hb1 : 1 ≤ b := by obtain ⟨j,hj⟩ := hb; omega
    have hp : 2^(k+1) ≤ 2^m := (Nat.le_mul_of_pos_right _ hb1).trans hle
    have hkm : k+1 ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hp
    intro hdiv
    have hz := Nat.modEq_zero_iff_dvd.mpr (dvd_trans (pow_dvd_pow 2 hkm) hdiv)
    have hv := (even_blocks k b a m hm he).symm.trans hz
    have dd := Nat.modEq_zero_iff_dvd.mp hv
    rw [pow_succ, Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos k)] at dd
    obtain ⟨j,hj⟩ := hb
    omega

theorem even_exponent_all (a u m t : ℕ) (ha : 0<a) (hu : 0<u)
    (hm : 0<m) (he : Even m) :
    (∑ i ∈ range (u+1), (a+i)^m) ≠ 2^t := by
  intro eq
  rcases Nat.even_or_odd (u+1) with hel | hol
  · exact even_length (by omega) hel ha hm he t eq
  have hp : 2 ≤ 2^m := calc
    2 = 2^1 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hm
  have hl := Nat.le_of_dvd (show 0 < 2^m-1 by omega) (length_dvd_mersenne hol hm eq)
  have hbig : 2^m ≤ (∑ i ∈ range (u+1), (a+i)^m) := calc
    _ ≤ (a+1)^m := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := single_le_sum (fun i _ => Nat.zero_le ((a+i)^m)) (mem_range.mpr (by omega : 1 < u+1))
  rw [eq] at hbig
  have ht := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hbig
  have hd : 2^m ∣ (∑ i ∈ range (u+1), (a+i)^m) := eq ▸ pow_dvd_pow 2 ht
  obtain ⟨j,hj⟩ := hol
  rcases Nat.even_or_odd a with hea | hoa
  · have divfirst := pow_dvd_pow_of_dvd (even_iff_two_dvd.mp hea) m
    rw [sum_range_succ', Nat.add_zero] at hd
    have htail : 2^m ∣ ∑ i ∈ range u, ((a+1)+i)^m := by
      have hsum : (∑ i ∈ range u, ((a+1)+i)^m) = ∑ i ∈ range u, (a+(i+1))^m := by
        exact sum_congr rfl fun i _ => by rw [show (a+1)+i=a+(i+1) by omega]
      rw [hsum]
      exact (Nat.dvd_add_iff_left divfirst).mpr hd
    exact short_even_block (a+1) hu ⟨j,by omega⟩ hm he (by omega) htail
  · obtain ⟨i,hi⟩ := hoa
    have heven : Even (a+(u+1)) := ⟨i+j+1,by omega⟩
    have hend := pow_dvd_pow_of_dvd (even_iff_two_dvd.mp heven) m
    have haug : 2^m ∣ ∑ i ∈ range (u+1+1), (a+i)^m := by
      rw [sum_range_succ]; exact dvd_add hd hend
    exact short_even_block a (by omega) ⟨j+1,by omega⟩ hm he (by omega) haug

theorem no_power_of_two (a u m t : ℕ) (ha : 0<a) (hu : 0<u) (hm : 0<m) :
    (∑ i ∈ range (u+1), (a+i)^m) ≠ 2^t := by
  rcases Nat.even_or_odd m with he | ho
  · exact even_exponent_all a u m t ha hu hm he
  · exact odd_exponent a u m t ha hu ho

end ConsecutivePowers

theorem OMA.solution : type_of% @OMA.S_mo_348186.main := by
  intro n u m t hn hu hm _
  exact ConsecutivePowers.no_power_of_two n u m t hn hu hm
