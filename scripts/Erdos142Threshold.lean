import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# An exact finite range for the extremal number in Erdős 142
The boundary corresponds to a mixed van der Waerden number studied by
Landman, Robertson and Culver (arXiv:math/0507019), and subsequent authors. The bridge to the project's progression convention uses the
two lemmas from the merged reductions R2 and R2.H1.R1.
-/
namespace ProgressionThreshold
open Finset

def Free (S : Finset ℕ) (k : ℕ) : Prop :=
  ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i*d ∈ S

/-- Every disjoint length-k block in the interval needs a different omitted point. -/
lemma interval_holes {k : ℕ} (hk : 0<k) {S : Finset ℕ} (hf : Free S k) (o n : ℕ) :
    n/k ≤ ((Icc (o+1) (o+n)) \ S).card := by
  classical
  have gap (j : ℕ) : ∃ x, o+j*k < x ∧ x ≤ o+(j+1)*k ∧ x ∉ S := by
    by_contra! h
    apply hf
    refine ⟨o+j*k+1,1,by decide,?_⟩
    intro i hi
    apply h
    · simp only [Nat.mul_one]; omega
    · simp only [Nat.mul_one, Nat.add_mul, Nat.one_mul]; omega
  choose f hlo hhi hout using gap
  have maps : Set.MapsTo f (↑(range (n/k)) : Set ℕ) (↑((Icc (o+1) (o+n)) \ S) : Set ℕ) := by
    intro j hj
    have h : j+1 ≤ n/k := mem_range.mp hj
    have h' := (Nat.le_div_iff_mul_le hk).mp h
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by have := hlo j; omega, by have := hhi j; omega⟩, hout j⟩
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun j ↦ (hhi j).trans_lt (hlo (j+1))
  simpa using card_le_card_of_injOn f maps mono.injective.injOn

lemma integer_upper {k N : ℕ} (hk : 0<k) {S : Finset ℕ} (hs : S ⊆ Icc 1 N)
    (hf : Free S k) : S.card + N/k ≤ N := by
  have hole := interval_holes hk hf 0 N
  have size := Finset.card_sdiff_add_card_eq_card hs
  simp only [Nat.zero_add, Nat.card_Icc] at hole size
  omega

lemma contains_multiple {k d a : ℕ} (hk : 0<k) (hc : d.Coprime k) :
    ∃ i < k, k ∣ a+i*d := by
  have : NeZero k := ⟨hk.ne'⟩
  let u : ZMod k := -(a : ZMod k) * (d : ZMod k)⁻¹
  refine ⟨u.val,u.val_lt,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  dsimp [u]
  rw [mul_assoc, mul_comm ((d : ZMod k)⁻¹) _, ZMod.coe_mul_inv_eq_one _ hc]
  simp

def sieve (k N : ℕ) := (Icc 1 N).filter (fun x ↦ ¬ k ∣ x)

lemma sieve_card (k N : ℕ) : (sieve k N).card = N-N/k := by
  classical
  have dvdCount : ((Icc 1 N).filter fun x ↦ k ∣ x).card = N/k := by
    rw [← Nat.card_multiples N k]
    apply Finset.card_bij (fun a _ ↦ a-1)
    · intro a ha
      obtain ⟨ha,hd⟩ := mem_filter.mp ha
      have := mem_Icc.mp ha
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa [show a-1+1=a by omega] using hd⟩
    · intro a ha b hb e
      have := (mem_Icc.mp (mem_filter.mp ha).1).1
      have := (mem_Icc.mp (mem_filter.mp hb).1).1
      omega
    · intro b hb
      obtain ⟨hb,hd⟩ := mem_filter.mp hb
      have := mem_range.mp hb
      exact ⟨b+1,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hd⟩,by omega⟩
  have h := card_filter_add_card_filter_not (s := Icc 1 N) (fun x ↦ k ∣ x)
  change ((Icc 1 N).filter fun x ↦ ¬k ∣ x).card = _
  rw [dvdCount,Nat.card_Icc] at h
  omega

lemma sieve_free {k N : ℕ} (hk : 2≤k) (hn : N≤k.minFac*(k-1)) : Free (sieve k N) k := by
  rintro ⟨a,d,hd,mem⟩
  have ha := (mem_Icc.mp (mem_filter.mp (mem 0 (by omega))).1).1
  have he := (mem_Icc.mp (mem_filter.mp (mem (k-1) (by omega))).1).2
  simp only [zero_mul,add_zero] at ha
  have hdlt : d<k.minFac := by
    by_contra! hh
    have := Nat.mul_le_mul_left (k-1) hh
    rw [Nat.mul_comm (k-1) k.minFac] at this
    omega
  obtain ⟨i,hi,hm⟩ := contains_multiple (a := a) (by omega : 0<k) (Nat.coprime_of_lt_minFac hd.ne' hdlt).symm
  exact (mem_filter.mp (mem i hi)).2 hm


lemma split_holes {k N x : ℕ} (hk : 0<k) {S : Finset ℕ} (hf : Free S k)
    (hx : 1 ≤ x) (hN : x ≤ N) (hm : x ∉ S) :
    (x-1)/k + (N-x)/k + 1 ≤ ((Icc 1 N) \ S).card := by
  classical
  let L := Icc 1 (x-1) \ S
  let R := Icc (x+1) N \ S
  have l : (x-1)/k ≤ L.card := by simpa [L] using interval_holes hk hf 0 (x-1)
  have r : (N-x)/k ≤ R.card := by
    simpa [R, Nat.add_sub_of_le hN] using interval_holes hk hf x (N-x)
  have dis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro y hL hR
    have := (mem_Icc.mp (mem_sdiff.mp hL).1).2
    have := (mem_Icc.mp (mem_sdiff.mp hR).1).1
    omega
  have no : x ∉ L ∪ R := by
    intro h
    rcases mem_union.mp h with h|h
    · have := (mem_Icc.mp (mem_sdiff.mp h).1).2; omega
    · have := (mem_Icc.mp (mem_sdiff.mp h).1).1; omega
  have sub : insert x (L ∪ R) ⊆ Icc 1 N \ S := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hx,hN⟩, hm⟩
    rcases mem_union.mp hy with hy|hy
    · obtain ⟨hi,hs⟩ := mem_sdiff.mp hy
      obtain ⟨a,b⟩ := mem_Icc.mp hi
      exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨a,by omega⟩,hs⟩
    · obtain ⟨hi,hs⟩ := mem_sdiff.mp hy
      obtain ⟨a,b⟩ := mem_Icc.mp hi
      exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,b⟩,hs⟩
  have bound := card_le_card sub
  rw [card_insert_of_notMem no, card_union_of_disjoint dis] at bound
  omega

lemma complementary_quotients {p m i j : ℕ} (hm : 0<m) (total : i+j+1=p*m) :
    i/m+j/m+1=p := by
  have a := Nat.div_add_mod i m
  have b := Nat.div_add_mod j m
  have ci := Nat.mod_lt i hm
  have cj := Nat.mod_lt j hm
  apply le_antisymm
  · by_contra! hh
    have h := Nat.mul_le_mul_left m (show p+1 ≤ i/m+j/m+1 by omega)
    nlinarith only [a,b,total,h,Nat.zero_le (i%m),Nat.zero_le (j%m)]
  · by_contra! hh
    have h := Nat.mul_le_mul_left m (show i/m+j/m+2 ≤ p by omega)
    nlinarith

lemma critical_upper {k p : ℕ} (hk : 2≤k) (hp : 0<p) (div : p ∣ k)
    {S : Finset ℕ} (hs : S ⊆ Icc 1 (p*(k-1)+1)) (hf : Free S k) :
    S.card + p ≤ p*(k-1)+1 := by
  classical
  have miss : ∃ i < k, 1+i*p ∉ S := by
    by_contra! h
    exact hf ⟨1,p,hp,h⟩
  obtain ⟨i,hi,miss⟩ := miss
  let j := k-1-i
  have ij : i+j+1=k := by dsimp [j]; omega
  have xle : 1+i*p ≤ p*(k-1)+1 := by
    have := Nat.mul_le_mul_right p (show i≤k-1 by omega)
    nlinarith
  have g := split_holes (by omega : 0<k) hf (by omega : 1≤1+i*p) xle miss
  have left : 1+i*p-1=i*p := by omega
  have right : p*(k-1)+1-(1+i*p)=j*p := by
    have e : i+j=k-1 := by omega
    rw [← e]
    have expand : p*(i+j) = i*p+j*p := by ring
    rw [expand]; omega
  rw [left,right] at g
  obtain ⟨m, em⟩ := div
  have hm : 0<m := by
    by_contra! hz
    have hm0 : m=0 := by omega
    rw [hm0,mul_zero] at em
    omega
  have q := complementary_quotients (i := i) (j := j) hm (ij.trans em)
  have simpdiv (z : ℕ) : z*p/k=z/m := by rw [em,Nat.mul_comm p m,Nat.mul_div_mul_right _ _ hp]
  rw [simpdiv,simpdiv,q] at g
  have h := card_sdiff_add_card_eq_card hs
  rw [Nat.card_Icc] at h
  omega

lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

lemma free_of_noAP {V : Finset ℕ} {k : ℕ} (hk : 1 < k)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ V) :
    (V : Set ℕ).IsAPOfLengthFree k := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  intro T hsub hT
  obtain ⟨a, d, hcard, hterms⟩ := hT
  have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
    rw [hterms]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hd : 0 < d := by
    by_contra! h
    have he : d = 0 := Nat.eq_zero_of_le_zero h
    have hs : T = {a} := by
      apply Set.Subset.antisymm
      · rw [hterms, he]
        rintro _ ⟨i, -, rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa using hmem 0 (by omega)
    rw [hs] at hcard
    exact hk'.ne (by simpa using hcard)
  exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim


noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

theorem bound_of_uniform {k N B : ℕ} (hk : 2≤k)
    (h : ∀ S : Finset ℕ, S ⊆ Icc 1 N → Free S k → S.card ≤ B) : r k N ≤ B := by
  apply csSup_le'
  rintro _ ⟨S, hs, hf, rfl⟩
  exact h S hs (no_positive_step hk hf)

theorem witness_lower {k N : ℕ} (hk : 2≤k) {S : Finset ℕ} (hs : S ⊆ Icc 1 N)
    (hf : Free S k) : S.card ≤ r k N := by
  apply le_csSup
  · refine ⟨N,?_⟩
    rintro _ ⟨T, ht, _, rfl⟩
    exact (card_le_card ht).trans_eq (Nat.card_Icc _ _)
  · exact ⟨S,hs,free_of_noAP hk hf,rfl⟩

theorem exact_initial_range {k N : ℕ} (hk : 2≤k) (hN : N ≤ k.minFac*(k-1)) :
    r k N = N - N/k := by
  apply le_antisymm
  · apply bound_of_uniform hk
    intro S hs hf
    have := integer_upper (by omega) hs hf
    omega
  · rw [← sieve_card k N]
    exact witness_lower hk (filter_subset _ _) (sieve_free hk hN)

theorem exact_first_failure {k : ℕ} (hk : 2≤k) :
    r k (k.minFac*(k-1)+1) = k.minFac*(k-1)+1-k.minFac := by
  let p := k.minFac
  have hp : 0<p := Nat.minFac_pos _
  have hpk : p≤k := Nat.minFac_le (by omega)
  have hdiv : p ∣ k := Nat.minFac_dvd _
  change r k (p*(k-1)+1) = p*(k-1)+1-p
  apply le_antisymm
  · apply bound_of_uniform hk
    intro S hs hf
    have u := critical_upper hk hp hdiv hs hf
    omega
  · let n := p*(k-1)
    have krec : k-1+1=k := by omega
    have prec : p-1+1=p := by omega
    have h1 : (p-1)*k ≤ n := by dsimp [n]; nlinarith [congrArg (p*·) krec,congrArg (·*k) prec]
    have h2 : n < (p-1+1)*k := by dsimp [n]; nlinarith [congrArg (p*·) krec,congrArg (·*k) prec]
    have qeq : n/k=p-1 := by
      apply le_antisymm
      · have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0<k)).mpr h2
        omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
    have wit := witness_lower (N := n+1) hk
      (S := sieve k n) (fun x hx ↦ mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hx).1).1,
        by have := (mem_Icc.mp (mem_filter.mp hx).1).2; omega⟩) (sieve_free hk (le_refl _))
    rw [sieve_card,qeq] at wit
    change n+1-p ≤ r k (n+1)
    omega

end ProgressionThreshold
#print axioms ProgressionThreshold.exact_initial_range
#print axioms ProgressionThreshold.exact_first_failure

