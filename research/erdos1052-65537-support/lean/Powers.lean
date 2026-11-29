import EvenComponent
import OMAReductions.R_Erdos1052_erdos_1052_R1

namespace EightPowers
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
private theorem prime_170557441 : Nat.Prime 170557441 := by
  refine lucas_primality 170557441 (11 : ZMod 170557441) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 170557441-1 = [2^15, 3^1, 5^1, 347^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^85278720 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^56852480 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^34111488 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 347)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^491520 ≠ 1
    reduce_mod_char
    decide

private theorem comp {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hd : p ∣ n) :
    p^n.factorization p+1 ∣ 2*n := by
  rw [← prod_eq_two_mul h, add_comm]
  exact Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r)
    (Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩)

private theorem liftPrime {n p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ 2*n) : p ∣ n :=
  ((Nat.coprime_primes hp Nat.prime_two).mpr hne).dvd_of_dvd_mul_left hd

private theorem simple {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hn : ¬ p^2 ∣ n) : n.factorization p = 1 := by
  have := hp.factorization_pos_of_dvd h.2.ne' hd
  have := mt (hp.pow_dvd_iff_le_factorization h.2.ne').mpr hn
  omega

private theorem seed {b e k r : ℕ} (he : e % (2*k) = k) (hr : r ∣ b^k+1) :
    r ∣ b^e+1 := by
  have eqn := Nat.div_add_mod e (2*k)
  rw [he] at eqn
  have heq : k*(2*(e/(2*k))+1) = e := by
    calc
      _ = (2*k)*(e/(2*k))+k := by ring
      _ = e := eqn
  have ho : Odd (2*(e/(2*k))+1) := ⟨_,rfl⟩
  have hd := ho.nat_add_dvd_pow_add_pow (b^k) 1
  rw [one_pow, ←pow_mul, heq] at hd
  exact hr.trans hd



theorem multiplicity {n r y : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (rm : r∈S) (same : S={65537,r,y}) (bound : y ≤ 94465)
    (ban : ∀ q : ℕ,q.Prime → q<2100 →
      ¬(q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) → ¬q∣n)
    (sat3 : ∀ p : ℕ,p.Prime → p∣n → p≠5 → ¬3∣p^n.factorization p+1)
    (which : r=14379237889 ∨ r=70657 ∨ r=341114881 ∨ r=170557441) :
    16∣n.factorization r ∧ (r=70657 → 32∣n.factorization r) ∧
    (r=170557441 → 64∣n.factorization r) := by
  obtain ⟨rp,r2,rs⟩ := (hS _).mp rm
  have rd := (dvd_pow_self r (by decide : 2≠0)).trans rs
  have rc := comp hn rp rd
  have get {q k : ℕ} (pr : q.Prime) (h2 : q≠2)
      (he : n.factorization r%(2*k)=k) (d : q∣r^k+1) : q∣n :=
    liftPrime pr h2 ((seed he d).trans rc)
  have kill {q k : ℕ} (pr : q.Prime) (h2 : q≠2)
      (hq : q<2100) (bad : ¬(q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607))
      (d : q∣r^k+1) : n.factorization r%(2*k)≠k :=
    fun he => ban q pr hq bad (get pr h2 he d)
  have repeatMem {q : ℕ} (pr : q.Prime) (h2 : q≠2) (h5 : q≠5) (res : q%3=2) (div : q∣n) : q∈S := by
    by_contra no
    have sq : ¬q^2∣n := fun d => no ((hS _).mpr ⟨pr,h2,d⟩)
    have hd := sat3 q pr div h5
    rw [simple hn pr div sq,pow_one] at hd
    apply hd
    omega
  rcases which with rfl|rfl|rfl|rfl
  · have h0 := kill (k:=1) (by norm_num : Nat.Prime 83) (by decide) (by decide) (by decide) (by decide +kernel)
    have h1 := kill (k:=2) (by norm_num : Nat.Prime 613) (by decide) (by decide) (by decide) (by decide +kernel)
    have h2 := kill (k:=4) (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide +kernel)
    have h3 := kill (k:=8) (by norm_num : Nat.Prime 193) (by decide) (by decide) (by decide) (by decide +kernel)
    omega
  · have h0 := kill (k:=1) (by norm_num : Nat.Prime 103) (by decide) (by decide) (by decide) (by decide +kernel)
    have h1 := kill (k:=2) (by norm_num : Nat.Prime 1861) (by decide) (by decide) (by decide) (by decide +kernel)
    have h2 := kill (k:=4) (by norm_num : Nat.Prime 41) (by decide) (by decide) (by decide) (by decide +kernel)
    have h3 := kill (k:=8) (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide +kernel)
    have h4 := kill (k:=16) (by norm_num : Nat.Prime 577) (by decide) (by decide) (by decide) (by decide +kernel)
    omega
  · have h0 : n.factorization 341114881%2≠1 := by
      intro he
      have dp := get (k:=1) prime_170557441 (by decide) he (by decide)
      have ns : 170557441∉S := by rw [same]; simp only [mem_insert,mem_singleton];omega
      have sq : ¬170557441^2∣n := fun d => ns ((hS _).mpr ⟨prime_170557441,by decide,d⟩)
      have cc := comp hn prime_170557441 dp
      rw [simple hn prime_170557441 dp sq,pow_one] at cc
      exact ban 11 (by decide) (by decide) (by decide) (liftPrime (by decide) (by decide)
        ((by decide : 11∣170557441+1).trans cc))
    have h1 := kill (k:=2) (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide +kernel)
    have h2 := kill (k:=4) (by norm_num : Nat.Prime 337) (by decide) (by decide) (by decide) (by decide +kernel)
    have h3 := kill (k:=8) (by norm_num : Nat.Prime 1889) (by decide) (by decide) (by decide) (by decide +kernel)
    omega
  · have h0 := kill (k:=1) (by norm_num : Nat.Prime 11) (by decide) (by decide) (by decide) (by decide +kernel)
    have h1 : n.factorization 170557441%4≠2 := by
      intro he
      have pr : Nat.Prime 10168877 := by norm_num
      have m := repeatMem pr (by decide) (by decide) (by decide)
        (get pr (by decide) (k:=2) he (by decide))
      rw [same] at m
      simp only [mem_insert,mem_singleton] at m
      omega
    have h2 := kill (k:=4) (by norm_num : Nat.Prime 73) (by decide) (by decide) (by decide) (by decide +kernel)
    have h3 := kill (k:=8) (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide +kernel)
    have h4 : n.factorization 170557441%32≠16 := by
      intro he
      have pr : Nat.Prime 20129 := by norm_num
      have pm := repeatMem pr (by decide) (by decide) (by decide)
        (get pr (by decide) (k:=16) he (by decide +kernel))
      rw [same] at pm
      simp only [mem_insert,mem_singleton] at pm
      have ye : y=20129 := by omega
      have unique (q : ℕ) (qp : q.Prime) (q2 : q≠2) (qr : q%3=2)
          (qd : q∣170557441^16+1) : q=20129 := by
        have q5 : q≠5 := by rintro rfl; exact (by decide +kernel : ¬5∣170557441^16+1) qd
        have qm := repeatMem qp q2 q5 qr (get qp q2 (k:=16) he qd)
        rw [same,ye] at qm
        simp only [mem_insert,mem_singleton] at qm
        rcases qm with rfl|rfl|eq
        · exact False.elim ((by decide +kernel : ¬65537∣170557441^16+1) qd)
        · norm_num at qr
        · exact eq
      have sq := EightEvenComponent.square_required (z:=170557441) (j:=16) (w:=20129)
        (by decide) (by decide) pr (by decide) (by decide) (by decide +kernel) unique
      exact (by decide +kernel : ¬20129^2∣170557441^16+1) sq
    have h5 := kill (k:=32) (by norm_num : Nat.Prime 193) (by decide) (by decide) (by decide) (by decide +kernel)
    omega
end EightPowers
