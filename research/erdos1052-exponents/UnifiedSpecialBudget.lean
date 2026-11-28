import UnitaryFiveBudget

/-! Inject special seed primes into the sources of three. The residue-three
factor lemma is from studer, merged reduction #35627. -/
namespace RefinedBudget
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main

private theorem exists_two (n : ℕ) : n%3=2 → ∃ p, p.Prime ∧ p∣n ∧ p%3=2 := by
  induction n using Nat.recOnMul with
  | zero => norm_num
  | one => norm_num
  | prime p hp => intro h; exact ⟨p,hp,dvd_rfl,h⟩
  | mul a b ha hb =>
    intro h
    rw [Nat.mul_mod] at h
    have am := Nat.mod_lt a (by decide : 0<3)
    have bm := Nat.mod_lt b (by decide : 0<3)
    have e : a%3=2 ∨ b%3=2 := by
      by_contra! hn
      have a01 : a%3=0 ∨ a%3=1 := by omega
      have b01 : b%3=0 ∨ b%3=1 := by omega
      rcases a01 with aa | aa <;> rcases b01 with bb | bb <;> simp [aa,bb] at h
    rcases e with ea | eb
    · obtain ⟨p,hp,dv,ep⟩ := ha ea
      exact ⟨p,hp,dv.trans (dvd_mul_right _ _),ep⟩
    · obtain ⟨p,hp,dv,ep⟩ := hb eb
      exact ⟨p,hp,dv.trans (dvd_mul_left _ _),ep⟩

private theorem kernel_budget {m e b : ℕ} {P S : Finset ℕ} (hP : ∀ p∈P,p.Prime ∧ p≠2)
    (no3 : 3∉P) (E : (2^m+1)*b*∏ p∈P,(p+1)=2^(m+1)*3^e*∏ p∈P,p)
    (sub : S⊆P) (h : 3^(e+1)∣(2^m+1)*∏ p∈S,(p+1)) : False := by
  have dv := mul_dvd_mul_left (2^m+1) (prod_dvd_prod_of_subset S P (fun p : ℕ => p+1) sub)
  have whole := h.trans (dv.trans (show (2^m+1)*(∏ p∈P,(p+1))∣(2^m+1)*b*(∏ p∈P,(p+1)) from ⟨b,by ring⟩))
  rw [E,pow_succ,show 2^(m+1)*3^e*(∏ p∈P,p)=3^e*(2^(m+1)*(∏ p∈P,p)) by ring] at whole
  exact three_not_dvd_rhs hP no3 (Nat.dvd_of_mul_dvd_mul_left (by positivity) whole)

theorem capacity_from_product {m e b k j : ℕ} {P R : Finset ℕ} (hP : ∀ p∈P,p.Prime ∧ p≠2) (no3 : 3∉P)
    (E : (2^m+1)*b*∏ p∈P,(p+1) = 2^(m+1)*3^e*∏ p∈P,p)
    (seed_power : 3^k∣2^m+1) 
    (product_power : 3^((P.filter (fun p => p%3=2)).card+j)∣∏ p∈P.filter (fun p => p%3=2),(p+1))
    (special : ∀ q∈R, q.Prime ∧ q≠3 ∧ q%8=3 ∧ q∣2^m+1) :
    R.card+j+k≤e := by
  classical
  have hK : ∀ q:ℕ, q.Prime → q∣3^e → q∈({3}:Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child,seed,unique,apart,_,_,_,_⟩ := facts hP hK E
  let T := P.filter (fun p => p%3=2)
  have inP {q : ℕ} (hq : q∈R) : q∈P := by
    obtain ⟨pr,diff,res,dv⟩ := special q hq
    exact seed q pr (by omega) (by simpa using diff) dv
  have chooseSource (q : R) : ∃ s∈T,s=q.val ∨ s∣q.val+1 := by
    obtain ⟨pr,q3,res,dv⟩ := special q.val q.property
    by_cases direct : q.val%3=2
    · exact ⟨q.val,mem_filter.mpr ⟨inP q.property,direct⟩,Or.inl rfl⟩
    · have notzero : q.val%3≠0 := by
        intro z
        exact q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp
          (Nat.dvd_iff_mod_eq_zero.mpr z)).symm
      let u := (q.val+1)/4
      have qu : q.val+1=4*u := by dsimp [u]; omega
      have uodd : u%2=1 := by dsimp [u]; omega
      have um : u%3=2 := by omega
      obtain ⟨s,sp,su,sm⟩ := exists_two u um
      have s2 : s≠2 := by rintro rfl; omega
      have s3 : s∉({3}:Finset ℕ) := by simp; omega
      have edge : s∣q.val+1 := qu ▸ su.trans (dvd_mul_left u 4)
      exact ⟨s,mem_filter.mpr ⟨child s sp s2 s3 _ (inP q.property) edge,sm⟩,Or.inr edge⟩
  let f (q : R) : T := ⟨(chooseSource q).choose,(chooseSource q).choose_spec.1⟩
  have rule (q : R) : (f q).val=q.val ∨ (f q).val∣q.val+1 := (chooseSource q).choose_spec.2
  have injective : Function.Injective f := by
    intro q r same
    have eq := congrArg Subtype.val same
    let s := (f q).val
    have tq : s∈P ∧ s%3=2 := mem_filter.mp (f q).property
    have t3 : s∉({3}:Finset ℕ) := by simp; intro h; rw [h] at tq; norm_num at tq
    have prop := hP s tq.1
    have rq : s=q.val ∨ s∣q.val+1 := rule q
    have rr : s=r.val ∨ s∣r.val+1 := by
      change (f q).val=r.val ∨ (f q).val∣r.val+1
      rw [eq]
      exact rule r
    apply Subtype.ext
    rcases rq with a|a <;> rcases rr with b|b
    · exact a.symm.trans b
    · have sd : s∣2^m+1 := a ▸ (special q.val q.property).2.2.2
      exact (apart s prop.1 prop.2 t3 sd r.val (inP r.property) b).elim
    · have sd : s∣2^m+1 := b ▸ (special r.val r.property).2.2.2
      exact (apart s prop.1 prop.2 t3 sd q.val (inP q.property) a).elim
    · exact unique s prop.1 prop.2 t3 q.val (inP q.property) r.val (inP r.property) a b
  have size : R.card≤T.card := by simpa using Fintype.card_le_of_injective f injective
  have all : 3^(T.card+j+k)∣(2^m+1)*∏ p∈T,(p+1) := by
    rw [pow_add,mul_comm (3^(T.card+j))]
    exact mul_dvd_mul seed_power product_power
  by_contra! bad
  exact kernel_budget hP no3 E (filter_subset _ _) ((pow_dvd_pow 3 (by omega : e+1≤T.card+j+k)).trans all)


theorem capacity {m e b k : ℕ} {P R : Finset ℕ} (hP : ∀ p∈P,p.Prime ∧ p≠2) (no3 : 3∉P)
    (E : (2^m+1)*b*∏ p∈P,(p+1) = 2^(m+1)*3^e*∏ p∈P,p)
    (seed_power : 3^k∣2^m+1) (special : ∀ q∈R, q.Prime ∧ q≠3 ∧ q%8=3 ∧ q∣2^m+1) :
    R.card+k≤e := by
  classical
  let T := P.filter (fun p => p%3=2)
  have productD : 3^T.card∣∏ p∈T,(p+1) := by
    rw [← prod_const]
    exact prod_dvd_prod_of_dvd _ _ fun p hp => by
      have mod := (mem_filter.mp hp).2
      change p%3=2 at mod
      omega
  have out := capacity_from_product (j:=0) hP no3 E seed_power (by simpa [T] using productD) special
  simpa using out

theorem capacity_nine {m e b k x : ℕ} {P R : Finset ℕ} (hP : ∀ p∈P,p.Prime ∧ p≠2) (no3 : 3∉P)
    (E : (2^m+1)*b*∏ p∈P,(p+1) = 2^(m+1)*3^e*∏ p∈P,p)
    (seed_power : 3^k∣2^m+1) (inside : x∈P) (nine : 9∣x+1) (special : ∀ q∈R, q.Prime ∧ q≠3 ∧ q%8=3 ∧ q∣2^m+1) :
    R.card+1+k≤e := by
  classical
  let T := P.filter (fun p => p%3=2)
  have xT : x∈T := mem_filter.mpr ⟨inside,by omega⟩
  have rest : 3^(T.erase x).card∣∏ p∈T.erase x,(p+1) := by
    rw [← prod_const]
    exact prod_dvd_prod_of_dvd _ _ fun p hp => by
      have mod := (mem_filter.mp (show p∈T from mem_of_mem_erase hp)).2
      change p%3=2 at mod
      omega
  have counted : 3^(T.card+1)∣∏ p∈T,(p+1) := by
    have card := card_erase_add_one xT
    have total : T.card+1=2+(T.erase x).card := by omega
    rw [← mul_prod_erase T (fun p : ℕ => p+1) xT, total, pow_add]
    exact mul_dvd_mul nine rest
  exact capacity_from_product hP no3 E seed_power counted special

#print axioms capacity_from_product
#print axioms capacity
#print axioms capacity_nine
end RefinedBudget
