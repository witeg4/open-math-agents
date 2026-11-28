import OMAStatements.S_mo_373001

/-!
# A commutator-power twist in PSL(2,11)

Take A = [[0,1],[-1,0]] and B = [[1,2],[0,1]] in SL(2,11).
The image of A has order two and the images generate the projective group.
Writing C = A⁻¹B⁻¹AB, conjugation by C³ fixes A and sends B to AB modulo signs.
Both assertions are checked using the actual matrices and the quotient by the center.
-/

namespace OMA.S_mo_373001
open scoped MatrixGroups
open Matrix

namespace Twist
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
abbrev F := ZMod 11
abbrev S := SL(2,F)
abbrev P := PSL(2,F)
private def A : S := ⟨!![0,1;10,0],by decide⟩
private def B : S := ⟨!![1,2;0,1],by decide⟩
private def Z : S := ⟨!![10,0;0,10],by decide⟩
private def C : S := ⟨!![1,2;2,5],by decide⟩
private def H : S := ⟨!![7,4;4,4],by decide⟩
private def π : S →* P := QuotientGroup.mk' (Subgroup.center S)

private lemma Z_trivial : π Z = 1 := by
  apply (QuotientGroup.eq_one_iff Z).2
  apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
  exact ⟨10,by decide,by decide⟩

private lemma A_nontrivial : π A ≠ 1 := by
  intro h
  have hc := (QuotientGroup.eq_one_iff A).1 h
  have he := Subgroup.mem_center_iff.mp hc B
  exact (by decide : B*A ≠ A*B) he

private lemma ord_A : orderOf (π A) = 2 := by
  apply orderOf_eq_prime _ A_nontrivial
  rw [← map_pow,show A^2=Z by decide,Z_trivial]

private lemma twist : let a := π A; let b := π B
    let g := (a⁻¹*b⁻¹*a*b)^3
    g*a*g⁻¹ = a ∧ g*b*g⁻¹ = a*b := by
  dsimp only
  have hc : A⁻¹*B⁻¹*A*B = C := by decide
  have hh : C^3 = H := by decide
  have ha : H*A*H⁻¹ = Z*A := by decide
  have hb : H*B*H⁻¹ = Z*(A*B) := by decide
  have hp : ((π A)⁻¹*(π B)⁻¹*π A*π B)^3=π H := by
    rw [← map_inv,← map_inv,← map_mul,← map_mul,← map_mul,hc,← map_pow,hh]
  rw [hp]
  constructor
  · rw [← map_mul,← map_inv,← map_mul,ha,map_mul,Z_trivial,one_mul]
  · rw [← map_mul,← map_inv,← map_mul,hb,map_mul,Z_trivial,one_mul,map_mul]

private lemma generates : Subgroup.closure {π A, π B} = ⊤ := by
  let K : Subgroup P := Subgroup.closure {π A,π B}
  have ha : π A ∈ K := Subgroup.subset_closure (by simp)
  have hb : π B ∈ K := Subgroup.subset_closure (by simp)
  let up (c : F) : S := Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) c
  let down (c : F) : S := Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) c
  have hU : π (up 1) ∈ K := by
    have he : up 1 = B^6 := by decide
    rw [he,map_pow]
    exact K.pow_mem hb 6
  have hD : π (down 1) ∈ K := by
    have he : down 1 = A*(up 1)⁻¹*A⁻¹ := by decide
    rw [he,map_mul,map_mul,map_inv,map_inv]
    exact K.mul_mem (K.mul_mem ha (K.inv_mem hU)) (K.inv_mem ha)
  have alltr {i j : Fin 2} (hij : i ≠ j)
      (h1 : π (Matrix.SpecialLinearGroup.transvection hij 1) ∈ K) (c : F) :
      π (Matrix.SpecialLinearGroup.transvection hij c) ∈ K := by
    have powers (n : ℕ) : π (Matrix.SpecialLinearGroup.transvection hij (n : F)) ∈ K := by
      induction n with
      | zero => simp [Matrix.SpecialLinearGroup.transvection_coeff_zero]
      | succ n ih =>
        rw [Nat.cast_succ, Matrix.SpecialLinearGroup.transvection_add, map_mul]
        exact K.mul_mem ih h1
    simpa using powers c.val
  have lifts (v : S) : π v ∈ K := by
    refine Matrix.SL2.transvection_induction (F := F) (fun u : S => π u ∈ K) ?_ ?_ v
    · intro i j hij c
      apply alltr hij
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact hU | exact hD
    · intro e f he hf
      rw [map_mul]
      exact K.mul_mem he hf
  apply top_unique
  intro p _
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center S) p
  exact lifts v

theorem witness : ∃ (G : Type) (_ : Group G), Finite G ∧ IsSimpleGroup G ∧
    ∃ (a b : G) (r : ℤ), Nat.Prime (orderOf a) ∧ Subgroup.closure {a,b} = ⊤ ∧
      let g := (a⁻¹*b⁻¹*a*b)^r
      g*a*g⁻¹=a ∧ g*b*g⁻¹=a*b := by
  have hc : 4 ≤ Nat.card F := by norm_num [F, Nat.card_eq_fintype_card]
  have hs : IsSimpleGroup P := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (F := F) hc
  have hf : Finite P := inferInstance
  refine ⟨P,(inferInstance : Group P),hf,hs,π A,π B,3,?_,generates,?_⟩
  · rw [ord_A]
    decide
  · simpa using twist

end Twist

namespace TwistOrder

/-- Once a,b generate a centerless group, the conjugator and the twisting element
have the same order. This does not require the group to be finite. -/
theorem orders {G : Type*} [Group G] {a b c g : G} (hgen : Subgroup.closure {a,b} = ⊤)
    (hz : Subgroup.center G = ⊥) (ha : Commute g a) (hc : Commute g c)
    (hb : g*b = c*b*g) : orderOf g = orderOf c := by
  have twists (n : ℕ) : g^n*b = c^n*b*g^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        g^(n+1)*b = g*(g^n*b) := by rw [pow_succ']; group
        _ = g*(c^n*b*g^n) := by rw [ih]
        _ = c^n*(g*b)*g^n := by simp only [← mul_assoc]; rw [(hc.pow_right n).eq]
        _ = c^(n+1)*b*g^(n+1) := by rw [hb,pow_succ c,pow_succ' g]; group
  have powers (n : ℕ) : g^n=1 ↔ c^n=1 := by
    constructor
    · intro h
      have e := twists n
      simpa [h] using (show c^n = (g^n*b)*(b*g^n)⁻¹ by rw [e]; group)
    · intro h
      have H : g^n ∈ Subgroup.centralizer ({a,b} : Set G) := by
        intro x hx
        rcases hx with hx | hx
        · subst x; exact (ha.pow_left n).eq.symm
        · obtain rfl : x=b := hx
          simpa [h] using (twists n).symm
      rw [← Subgroup.centralizer_closure, hgen] at H
      have H' : g^n ∈ Subgroup.center G := by simpa [Subgroup.centralizer_univ] using H
      rwa [hz] at H'
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((powers _).2 (pow_orderOf_eq_one c)))
    (orderOf_dvd_of_pow_eq_one ((powers _).1 (pow_orderOf_eq_one g)))


end TwistOrder

namespace TwistSquare
open Subgroup

private lemma mem_cyclic_of_equal_order {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {x y : G} (ho : orderOf x = orderOf y) : x ∈ zpowers y := by
  classical
  let _ := Fintype.ofFinite G
  let roots : Finset G := Finset.univ.filter (fun z : G => z ^ orderOf y = 1)
  have le : (zpowers y : Set G).toFinset ⊆ roots := by
    intro z hz
    obtain ⟨n,rfl⟩ := mem_zpowers_iff.mp (Set.mem_toFinset.mp hz)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [← zpow_natCast,← zpow_mul,mul_comm n,zpow_mul,zpow_natCast,pow_orderOf_eq_one,one_zpow]
  have hi : roots.card ≤ orderOf y := IsCyclic.card_pow_eq_one_le (orderOf_pos y)
  have he : (zpowers y : Set G).toFinset = roots := by
    apply Finset.eq_of_subset_of_card_le le
    simpa [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_zpowers] using hi
  apply Set.mem_toFinset.mp
  rw [he]
  simp [roots, ← ho, pow_orderOf_eq_one]

private lemma normalizes {G : Type*} [Group G] [Finite G] {a b : G}
    (h : b*a*b⁻¹ ∈ zpowers a) : b ∈ normalizer (zpowers a : Set G) := by
  apply mem_normalizer_iff_map_conj_eq.mpr
  rw [MonoidHom.map_zpowers]
  change zpowers (b*a*b⁻¹) = zpowers a
  apply Subgroup.eq_of_le_of_card_ge (zpowers_le_of_mem h)
  simp only [Nat.card_zpowers]
  exact ((MulAut.conj b).orderOf_eq a).symm.le

/-- Each element of the intersection gives a cyclic subgroup normalized by
both generators. A group without nontrivial cyclic normal subgroups forces
the two cyclic subgroups to be disjoint. -/
private lemma disjoint_of_twist {G : Type*} [Group G] [Finite G] {a b c g : G}
    (hgen : Subgroup.closure {a,b} = ⊤)
    (hn : ∀ u : G, (zpowers u).Normal → u=1)
    (ha : Commute a g) (hca : c ∈ zpowers a) (hc : Commute c g) (ho : orderOf c = orderOf g)
    (hb : b*g*b⁻¹ = c⁻¹*g) : Disjoint (zpowers a) (zpowers g) := by
  rw [Subgroup.disjoint_def]
  intro x hxc hxg
  obtain ⟨n, rfl⟩ := show x ∈ Submonoid.powers g from mem_powers_iff_mem_zpowers.mpr hxg
  let x : zpowers a := ⟨g^n,hxc⟩
  let v : zpowers a := ⟨c^n,(zpowers a).pow_mem hca n⟩
  have hv : orderOf v = orderOf x := by
    rw [← Subgroup.orderOf_coe v, ← Subgroup.orderOf_coe x]
    change orderOf (c^n) = orderOf (g^n)
    simp only [orderOf_pow, ho]
  have hvx := mem_cyclic_of_equal_order hv
  have inc : c^n ∈ zpowers (g^n) := by
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hvx
    exact ⟨k,congrArg Subtype.val hk⟩
  have na : a ∈ normalizer (zpowers (g^n) : Set G) := normalizes (by
    have he : a*g^n*a⁻¹=g^n := by rw [(ha.pow_right n).eq]; group
    rw [he]; exact mem_zpowers _)
  have nb : b ∈ normalizer (zpowers (g^n) : Set G) := normalizes (by
    have he : b*g^n*b⁻¹=(c^n)⁻¹*g^n := by
      calc
        b*g^n*b⁻¹ = (b*g*b⁻¹)^n := by exact (map_pow (MulAut.conj b) g n)
        _ = (c^n)⁻¹*g^n := by rw [hb,hc.inv_left.mul_pow,inv_pow]
    rw [he]; exact mul_mem (inv_mem inc) (mem_zpowers _))
  have htop : Subgroup.normalizer (zpowers (g^n) : Set G) = ⊤ := by
    apply top_unique
    rw [← hgen,Subgroup.closure_le]
    exact Set.pair_subset_iff.mpr ⟨na,nb⟩
  exact hn _ (Subgroup.normalizer_eq_top_iff.mp htop)

private lemma card_product {G : Type*} [Group G] [Finite G] {c g : G}
    (hc : Commute c g) {K : Subgroup G} (h1 : c ∈ K) (h2 : g ∈ K)
    (hd : Disjoint (zpowers c) (zpowers g)) : orderOf c * orderOf g ∣ Nat.card K := by
  let f : (zpowers c × zpowers g) →* K :=
    { toFun := fun x => ⟨x.1.val*x.2.val,K.mul_mem (zpowers_le_of_mem h1 x.1.property) (zpowers_le_of_mem h2 x.2.property)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := by
        rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩ ⟨⟨s,hs⟩,⟨t,ht⟩⟩
        obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
        obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hs
        have hcomm := ((hc.zpow_left j).zpow_right i).eq
        apply Subtype.ext
        change u*c^j*(g^i*t) = u*g^i*(c^j*t)
        simp only [mul_assoc]
        rw [← mul_assoc (c^j),hcomm,mul_assoc] }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    rintro ⟨x,y⟩ h
    have h := congrArg Subtype.val h
    change x.val*y.val = 1 at h
    have he := eq_inv_of_mul_eq_one_left h
    have hx : x.val=1 := (Subgroup.disjoint_def.mp hd) x.property (he ▸ (zpowers g).inv_mem y.property)
    have hy : y.val=1 := by simpa [hx] using h
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  simpa [Nat.card_prod, Nat.card_zpowers] using Subgroup.card_dvd_of_injective f inj


/-- The requested local bound, including the full order of the first generator. -/
theorem centralizer_bound {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (nonabelian : ¬ IsMulCommutative G) {a b g : G} {k : ℕ}
    (hgen : Subgroup.closure {a,b} = ⊤)
    (hfix : g*a*g⁻¹=a) (htwist : g*b*g⁻¹=a^k*b) :
    orderOf a * orderOf (a^k) ∣ Nat.card (Subgroup.centralizer ({a} : Set G)) := by
  have hz : Subgroup.center G = ⊥ := by
    rcases (inferInstance : (Subgroup.center G).Normal).eq_bot_or_eq_top with h|h
    · exact h
    · exact (nonabelian (Subgroup.center_eq_top_iff.mp h)).elim
  have hn (v : G) (hn : (zpowers v).Normal) : v=1 := by
    rcases hn.eq_bot_or_eq_top with h|h
    · simpa [h] using mem_zpowers v
    · have : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨v,h⟩
      exact (nonabelian inferInstance).elim
  have ha : Commute g a := by
    change g*a = a*g
    calc g*a = (g*a*g⁻¹)*g := by group
         _ = a*g := by rw [hfix]
  have hb : g*b = a^k*b*g := by
    calc g*b = (g*b*g⁻¹)*g := by group
         _ = a^k*b*g := by rw [htwist]
  have hback : b*g*b⁻¹=(a^k)⁻¹*g := by
    calc b*g*b⁻¹ = (a^k)⁻¹*(a^k*b*g)*b⁻¹ := by group
         _ = (a^k)⁻¹*g := by rw [← hb]; group
  have ho := TwistOrder.orders hgen hz ha (ha.pow_right k) hb
  have hd := disjoint_of_twist hgen hn ha.symm (npow_mem_zpowers a k) (ha.pow_right k).symm ho.symm hback
  have hprod := card_product ha.symm (K := Subgroup.centralizer ({a} : Set G))
    (Subgroup.mem_centralizer_singleton_iff.mpr rfl) (Subgroup.mem_centralizer_singleton_iff.mpr ha.eq) hd
  simpa only [ho] using hprod

/-- If k divides the order of a, then the square of the twist ratio divides the
group order. This applies in particular to the least positive twisting exponent. -/
theorem square_divides {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (nonabelian : ¬ IsMulCommutative G) {a b g : G} {k : ℕ} (hk : k ≠ 0) (hd : k ∣ orderOf a)
    (hgen : Subgroup.closure {a,b} = ⊤)
    (hfix : g*a*g⁻¹=a) (htwist : g*b*g⁻¹=a^k*b) :
    (orderOf a / k)^2 ∣ Nat.card G := by
  have h := centralizer_bound nonabelian hgen hfix htwist
  rw [orderOf_pow_of_dvd hk hd] at h
  have hs := (Subgroup.centralizer ({a} : Set G)).card_subgroup_dvd_card
  exact dvd_trans (by rw [pow_two]; exact mul_dvd_mul (Nat.div_dvd_of_dvd hd) dvd_rfl) (dvd_trans h hs)


end TwistSquare

namespace TwistMin
def realizes {G : Type*} [Group G] (a b : G) (n : ℕ) : Prop :=
  ∃ g : G, Commute g a ∧ g*b = a^n*b*g

/-- Remainders of a full order cycle are realized by inverse powers of a conjugator. -/
theorem least_dvd {G : Type*} [Group G] {a b : G} {k : ℕ}
    (hk : 0 < k) (h : realizes a b k)
    (least : ∀ n : ℕ, 0 < n → n < k → ¬ realizes a b n) : k ∣ orderOf a := by
  obtain ⟨g,ha,hb⟩ := h
  let q := orderOf a / k
  let r := orderOf a % k
  have hp (n : ℕ) : g^n*b = a^(k*n)*b*g^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc g^(n+1)*b = g*(g^n*b) := by rw [pow_succ']; group
           _ = g*(a^(k*n)*b*g^n) := by rw [ih]
           _ = a^(k*n)*(g*b)*g^n := by simp only [← mul_assoc]; rw [(ha.pow_right _).eq]
           _ = a^(k*(n+1))*b*g^(n+1) := by rw [hb,Nat.mul_succ,pow_add,pow_succ' g]; group
  have hrq : a^r*a^(k*q) = 1 := by
    rw [← pow_add,show r+k*q=orderOf a from Nat.mod_add_div _ _,pow_orderOf_eq_one]
  apply Nat.dvd_of_mod_eq_zero
  by_contra hne
  apply least r (Nat.pos_of_ne_zero hne) (Nat.mod_lt _ hk)
  refine ⟨(g^q)⁻¹,(ha.pow_left q).inv_left,?_⟩
  apply mul_left_cancel (a := g^q)
  calc g^q*((g^q)⁻¹*b) = b := by group
       _ = a^r*(a^(k*q)*b*g^q)*(g^q)⁻¹ := by rw [← mul_assoc,← mul_assoc,hrq]; group
       _ = a^r*(g^q*b)*(g^q)⁻¹ := by rw [hp]
       _ = g^q*(a^r*b*(g^q)⁻¹) := by
         simp only [← mul_assoc]
         rw [((ha.pow_left q).pow_right r).eq]

/-- The LCM of any collection of positive square divisors is a square divisor. -/
theorem lcm_square_dvd {ι : Type*} (s : Finset ι) (f : ι → ℕ) {N : ℕ} (hN : N ≠ 0)
    (h : ∀ i ∈ s, f i ^ 2 ∣ N) : (s.lcm f)^2 ∣ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ha := h i (Finset.mem_insert_self _ _)
    have hb := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have a0 : f i ≠ 0 := by rintro he; simpa [he,hN] using ha
    have b0 : s.lcm f ≠ 0 := by rintro he; simpa [he,hN] using hb
    rw [Finset.lcm_insert, lcm_eq_nat_lcm]
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero 2 (Nat.lcm_ne_zero a0 b0)) hN).mp
    have ea := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 a0) hN).mpr ha
    have eb := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 b0) hN).mpr hb
    intro p
    have ea := ea p
    have eb := eb p
    simp only [Nat.factorization_pow,Nat.factorization_lcm a0 b0,Finsupp.sup_apply,Finsupp.smul_apply,smul_eq_mul] at ea eb ⊢
    rcases le_total ((f i).factorization p) ((s.lcm f).factorization p) with hh|hh
    · simpa [sup_eq_right.mpr hh] using eb
    · simpa [sup_eq_left.mpr hh] using ea

/-- Any finite set of generating pairs gives the requested square-divisibility
bound for the LCM of the ratios of element order to least twisting exponent. -/
theorem lcm_of_least_twists {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (nonabelian : ¬ IsMulCommutative G) (s : Finset (G × G)) (k : G × G → ℕ)
    (hg : ∀ x ∈ s, Subgroup.closure {x.1,x.2} = ⊤)
    (hk : ∀ x ∈ s, 0 < k x ∧ realizes x.1 x.2 (k x) ∧
      ∀ n : ℕ, 0 < n → n < k x → ¬ realizes x.1 x.2 n) :
    (s.lcm (fun x => orderOf x.1 / k x))^2 ∣ Nat.card G := by
  apply lcm_square_dvd _ _ (Nat.card_pos.ne')
  intro x hx
  obtain ⟨hp,hr,hmin⟩ := hk x hx
  have hd := least_dvd hp hr hmin
  obtain ⟨g,ha,hb⟩ := hr
  apply TwistSquare.square_divides nonabelian hp.ne' hd (hg x hx) (g := g)
  · rw [ha.eq]; group
  · rw [hb]; group


end TwistMin
end OMA.S_mo_373001

theorem OMA.solution : type_of% @OMA.S_mo_373001.main :=
  OMA.S_mo_373001.Twist.witness
