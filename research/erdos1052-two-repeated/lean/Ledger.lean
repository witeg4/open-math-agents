import OMAReductions.R_Erdos1052_erdos_1052_R1

namespace TwoCoreLedger
open Finset

structure Model (n w z : ℕ) : Prop where
  unit : Erdos1052.IsUnitaryPerfect n
  repeated : ∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z
  wlo : 2100≤w
  whi : w≤24989
  zlo : 54525953≤z
  forced : ∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n
  below : ∀ q,q.Prime → q∣n → q<2100 →
    q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607

def component (n p : ℕ) := 1+p^(n.factorization p)

theorem support {n w z q : ℕ} (m : Model n w z) (pr : q.Prime) (hd : q∣n) :
    q∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨pr,hd,m.unit.2.ne'⟩

theorem component_dvd {n w z q : ℕ} (m : Model n w z) (mem : q∈n.primeFactors) :
    component n q∣2*n := by
  have h := dvd_prod_of_mem (component n) mem
  rw [show (∏ r∈n.primeFactors,component n r)=2*n from
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul m.unit] at h
  exact h

theorem odd_enters {n w z q : ℕ} (m : Model n w z) (pr : q.Prime) (odd : q≠2) (hd : q∣2*n) :
    q∈n.primeFactors := by
  apply support m pr
  exact (pr.dvd_mul.mp hd).resolve_left (fun h => odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))

theorem no_square {n w z q : ℕ} (m : Model n w z) (pr : q.Prime) (odd : q≠2)
    (qw : q≠w) (qz : q≠z) : ¬q^2∣2*n := by
  intro sq
  have q2 : ¬q∣2 := fun h => odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
  have ns := ((pr.coprime_iff_not_dvd.mpr q2).pow_left 2).dvd_of_dvd_mul_left sq
  exact (m.repeated q).mp ⟨pr,odd,ns⟩ |>.elim qw qz

theorem simple {n w z q : ℕ} (m : Model n w z) (pr : q.Prime) (odd : q≠2)
    (qw : q≠w) (qz : q≠z) (mem : q∈n.primeFactors) : n.factorization q=1 := by
  have pos := pr.factorization_pos_of_dvd m.unit.2.ne' (Nat.dvd_of_mem_primeFactors mem)
  by_contra! ne
  have sq := (pr.pow_dvd_iff_le_factorization m.unit.2.ne').mpr (show 2≤n.factorization q by omega)
  exact ((m.repeated q).mp ⟨pr,odd,sq⟩).elim qw qz

theorem successor {n w z q : ℕ} (m : Model n w z) (pr : q.Prime) (odd : q≠2)
    (qw : q≠w) (qz : q≠z) (mem : q∈n.primeFactors) : q+1=component n q := by
  simp [component,simple m pr odd qw qz mem,Nat.add_comm]

theorem collision {n w z r s q : ℕ} (m : Model n w z)
    (rm : r∈n.primeFactors) (sm : s∈n.primeFactors) (ne : r≠s)
    (qp : q.Prime) (odd : q≠2) (qw : q≠w) (qz : q≠z)
    (rd : q∣component n r) (sd : q∣component n s) : False := by
  have sub : ({r,s}:Finset ℕ)⊆n.primeFactors := by
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl <;> assumption
  have full := Finset.prod_dvd_prod_of_subset _ _ (component n) sub
  simp only [Finset.prod_insert (show r∉({s}:Finset ℕ) by simpa using ne),Finset.prod_singleton] at full
  rw [show (∏ u∈n.primeFactors,component n u)=2*n from
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul m.unit] at full
  exact no_square m qp odd qw qz (by simpa only [pow_two] using (Nat.mul_dvd_mul rd sd).trans full)

theorem saturated {n w z q x : ℕ} (m : Model n w z) (large : 2100≤x) (xm : x∈n.primeFactors)
    (sat : q∈([3,5,7,19] : List ℕ)) : ¬q∣component n x := by
  have known {r : ℕ} (pr : r.Prime) (rlo : 2<r) (rhi : r<2100)
      (tag : r∈([3,5,7,19,31,223,607] : List ℕ)) :
      r∈n.primeFactors ∧ r+1=component n r := by
    have mem := support m pr (m.forced r tag)
    exact ⟨mem,successor m pr (by omega) (by have := m.wlo; omega) (by have := m.zlo; omega) mem⟩
  have fails {r : ℕ} (pr : r.Prime) (rlo : 2<r) (rhi : r<2100)
      (tag : r∈([3,5,7,19,31,223,607] : List ℕ))
      (qp : q.Prime) (qlo : 2<q) (qhi : q<2100) (div : q∣r+1) : ¬q∣component n x := by
    obtain ⟨rm,eqn⟩ := known pr rlo rhi tag
    exact collision m rm xm (by omega) qp (by omega) (by have := m.wlo; omega)
      (by have := m.zlo; omega) (eqn ▸ div)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sat
  rcases sat with rfl|rfl|rfl|rfl
  · exact fails (r:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fails (r:=19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fails (r:=223) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fails (r:=607) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end TwoCoreLedger
