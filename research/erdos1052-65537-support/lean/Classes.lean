import Bridge
import OMAReductions.R_Erdos1052_erdos_1052_R1
-- Prime certificates and component lemmas from the parent by @Pixelstorm44.
namespace EightClasses
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
private theorem prime_14379237889 : Nat.Prime 14379237889 := by
  refine lucas_primality 14379237889 (29 : ZMod 14379237889) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 14379237889-1 = [2^9, 3^1, 23^1, 191^1, 2131^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^7189618944 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^4793079296 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^625184256 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 191)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^75283968 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2131)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^6747648 ≠ 1
    reduce_mod_char
    decide

private theorem prime_2478250459649 : Nat.Prime 2478250459649 := by
  refine lucas_primality 2478250459649 (3 : ZMod 2478250459649) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 2478250459649-1 = [2^9, 47^1, 241^1, 427327^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^1239125229824 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^52728733184 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 241)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^10283196928 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 427327)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^5799424 ≠ 1
    reduce_mod_char
    decide

private theorem prime_341114881 : Nat.Prime 341114881 := by
  refine lucas_primality 341114881 (11 : ZMod 341114881) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 341114881-1 = [2^16, 3^1, 5^1, 347^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^170557440 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^113704960 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^68222976 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 347)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^983040 ≠ 1
    reduce_mod_char
    decide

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

private theorem prime_730882049 : Nat.Prime 730882049 := by
  refine lucas_primality 730882049 (3 : ZMod 730882049) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 730882049-1 = [2^13, 13^1, 6863^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 730882049)^365441024 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 730882049)^56221696 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 6863)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 730882049)^106496 ≠ 1
    reduce_mod_char
    decide

private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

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

private theorem seed {e k r : ℕ} (he : e % (2*k) = k) (hr : r ∣ 65537^k+1) :
    r ∣ 65537^e+1 := by
  have eqn := Nat.div_add_mod e (2*k)
  rw [he] at eqn
  have heq : k*(2*(e/(2*k))+1) = e := by
    calc
      _ = (2*k)*(e/(2*k))+k := by ring
      _ = e := eqn
  have ho : Odd (2*(e/(2*k))+1) := ⟨_,rfl⟩
  have hd := ho.nat_add_dvd_pow_add_pow ((65537:ℕ)^k) 1
  rw [one_pow, ←pow_mul, heq] at hd
  exact hr.trans hd


def profile (e : ℕ) (S : Finset ℕ) : Prop :=
  (e%256=128 ∧ 14379237889∈S) ∨ (e%1024=512 ∧ 70657∈S) ∨
  (e%2048=1024 ∧ (341114881∈S ∨ 170557441∈S))

private theorem lift_twice {e k : ℕ} (hk : 0 < k) (hd : k ∣ e) (hm : e%(2*k) ≠ k) :
    2*k ∣ e := by
  obtain ⟨t,rfl⟩ := hd
  rcases Nat.even_or_odd t with ⟨u,hu⟩ | ⟨u,hu⟩
  · exact ⟨u,by rw [hu]; ring⟩
  · exfalso
    apply hm
    rw [hu,show k*(2*u+1) = k+2*k*u by ring,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

set_option maxHeartbeats 1500000 in
theorem classify {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (fm : 65537 ∈ S) (card : S.card = 3)
    (mass : (5001/5000:ℚ) < ∏ z∈S,(1+5/(z:ℚ)))
    (hlo : ¬8192 ∣ n.factorization 65537)
    (ban : ∀ q : ℕ,q.Prime → q<2100 →
      ¬(q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) → ¬q∣n)
    (sat3 : ∀ p : ℕ,p.Prime → p∣n → p≠5 → ¬3∣p^n.factorization p+1)
    (sat5 : ¬5∣65537^n.factorization 65537+1) : profile (n.factorization 65537) S := by
  classical
  let e := n.factorization 65537
  have f2 := ((hS _).mp fm).2.2
  have fd : 65537∣n := (dvd_pow_self 65537 (by decide : 2≠0)).trans f2
  have fc := comp hn (by norm_num : Nat.Prime 65537) fd
  have get {q k : ℕ} (pr : q.Prime) (h2 : q≠2)
      (he : e%(2*k)=k) (dr : q∣65537^k+1) : q∣n :=
    liftPrime pr h2 ((seed he dr).trans fc)
  have once {q : ℕ} (pr : q.Prime) (h2 : q≠2) (qd : q∣n) (absent : q∉S) : n.factorization q=1 :=
    simple hn pr qd (fun d => absent ((hS _).mpr ⟨pr,h2,d⟩))
  have next {p q : ℕ} (pp : p.Prime) (p2 : p≠2) (pd : p∣n) (pa : p∉S)
      (qp : q.Prime) (q2 : q≠2) (edge : q∣p+1) : q∣n := by
    have d := comp hn pp pd
    rw [once pp p2 pd pa,pow_one] at d
    exact liftPrime qp q2 (edge.trans d)
  have forced {k : ℕ} (he : e%(2*2^k)=2^k) (q : ℕ) (pr : q.Prime) (h2 : q≠2)
      (r : q%3=2) (d : q∣65537^(2^k)+1) (b : 94465 < q) : q∈S := by
    by_contra no
    have qd := get pr h2 he d
    have c := sat3 q pr qd (by omega)
    rw [once pr h2 qd no,pow_one] at c
    apply c
    omega
  by_contra no
  change ¬profile e S at no
  have h0 : e%2 ≠ 1 := by
    intro he
    exact ban 11 (by norm_num : Nat.Prime 11) (by decide) (by decide) (get (by norm_num : Nat.Prime 11) (by decide) (k:=1) he (by decide +kernel))
  have h1 : e%4 ≠ 2 := by
    intro he
    exact sat5 (seed (k:=2) he (by decide))
  have h2 : e%8 ≠ 4 := by
    intro he
    exact ban 17 (by norm_num : Nat.Prime 17) (by decide) (by decide) (get (by norm_num : Nat.Prime 17) (by decide) (k:=4) he (by decide +kernel))
  have h3 : e%16 ≠ 8 := by
    intro he
    exact ban 257 (by norm_num : Nat.Prime 257) (by decide) (by decide) (get (by norm_num : Nat.Prime 257) (by decide) (k:=8) he (by decide +kernel))
  have h4 : e%32 ≠ 16 := by
    intro he
    have four := EightBridge.four_from_pair (k:=4) (p:=4365089) fm mass (forced he) (by norm_num : Nat.Prime 4365089)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by exact Nat.odd_iff.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) EightPair.table4
    omega
  have h5 : e%64 ≠ 32 := by
    intro he
    exact ban 1409 (by norm_num : Nat.Prime 1409) (by decide) (by decide) (get (by norm_num : Nat.Prime 1409) (by decide) (k:=32) he (by decide +kernel))
  have h6 : e%128 ≠ 64 := by
    intro he
    exact ban 641 (by norm_num : Nat.Prime 641) (by decide) (by decide) (get (by norm_num : Nat.Prime 641) (by decide) (k:=64) he (by decide +kernel))
  have h7 : e%256 ≠ 128 := by
    intro he
    have pd := get prime_14379237889 (by decide) (k:=128) he (by decide +kernel)
    have pm : 14379237889∈S := by
      by_contra absent
      exact ban 83 (by norm_num : Nat.Prime 83) (by decide) (by decide)
        (next prime_14379237889 (by decide) pd absent (by norm_num : Nat.Prime 83) (by decide) (by decide))
    exact no (Or.inl ⟨he,pm⟩)
  have h8 : e%512 ≠ 256 := by
    intro he
    have four := EightBridge.four_from_pair (k:=8) (p:=2478250459649) fm mass (forced he) prime_2478250459649
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by exact Nat.odd_iff.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) EightPair.table8
    omega
  have h9 : e%1024 ≠ 512 := by
    intro he
    have pd := get (by norm_num : Nat.Prime 70657) (by decide) (k:=512) he (by decide +kernel)
    have pm : 70657∈S := by
      by_contra absent
      exact ban 103 (by norm_num : Nat.Prime 103) (by decide) (by decide)
        (next (by norm_num : Nat.Prime 70657) (by decide) pd absent (by norm_num : Nat.Prime 103) (by decide) (by decide))
    exact no (Or.inr (Or.inl ⟨he,pm⟩))
  have h10 : e%2048 ≠ 1024 := by
    intro he
    have pd := get prime_341114881 (by decide) (k:=1024) he (by decide +kernel)
    by_cases pm : 341114881∈S
    · exact no (Or.inr (Or.inr ⟨he,Or.inl pm⟩))
    have qd := next prime_341114881 (by decide) pd pm prime_170557441 (by decide) (by decide)
    by_cases qm : 170557441∈S
    · exact no (Or.inr (Or.inr ⟨he,Or.inr qm⟩))
    exact ban 11 (by norm_num : Nat.Prime 11) (by decide) (by decide)
      (next prime_170557441 (by decide) qd qm (by norm_num : Nat.Prime 11) (by decide) (by decide))
  have h11 : e%4096 ≠ 2048 := by
    intro he
    have four := EightBridge.four_from_pair (k:=11) (p:=730882049) fm mass (forced he) prime_730882049
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by exact Nat.odd_iff.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) EightPair.table11
    omega
  have h12 : e%8192 ≠ 4096 := by
    intro he
    have four := EightBridge.four_from_pair (k:=12) (p:=4513793) fm mass (forced he) (by norm_num : Nat.Prime 4513793)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by exact Nat.odd_iff.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel) EightPair.table12
    omega
  have d1 : 1 ∣ e := one_dvd _
  have d2 : 2 ∣ e := lift_twice (by decide) d1 h0
  have d4 : 4 ∣ e := lift_twice (by decide) d2 h1
  have d8 : 8 ∣ e := lift_twice (by decide) d4 h2
  have d16 : 16 ∣ e := lift_twice (by decide) d8 h3
  have d32 : 32 ∣ e := lift_twice (by decide) d16 h4
  have d64 : 64 ∣ e := lift_twice (by decide) d32 h5
  have d128 : 128 ∣ e := lift_twice (by decide) d64 h6
  have d256 : 256 ∣ e := lift_twice (by decide) d128 h7
  have d512 : 512 ∣ e := lift_twice (by decide) d256 h8
  have d1024 : 1024 ∣ e := lift_twice (by decide) d512 h9
  have d2048 : 2048 ∣ e := lift_twice (by decide) d1024 h10
  have d4096 : 4096 ∣ e := lift_twice (by decide) d2048 h11
  have d8192 : 8192 ∣ e := lift_twice (by decide) d4096 h12
  exact hlo d8192
end EightClasses
