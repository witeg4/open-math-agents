import ManyBinary

namespace EightWeighted
open Finset

/-- Each selected path requires a residue-one prime of its own. Removing those
primes and the named prime from S leaves the two-prime witnesses untouched. -/
theorem count {S L J : Finset ℕ} {r : ℕ} (w : 65537∈S) (named : r∈S) (rw' : r≠65537)
    (f : ℕ→ℕ) (inj : Set.InjOn f (↑J : Set ℕ))
    (single : ∀ j∈J, f j∈S ∧ f j%3=1 ∧ f j≠r)
    (odd : ∀ l∈L,Odd l) (cop : ∀ l∈L,∀ m∈L,l≠m → l.Coprime m)
    (sources : ∀ l∈L,∃ p q : ℕ,p∈S ∧ q∈S ∧ p.Prime ∧ q.Prime ∧
      p≠2 ∧ q≠2 ∧ p≠65537 ∧ q≠65537 ∧ p≠q ∧ p∣65536^l+1 ∧ q∣65536^l+1 ∧
      p%3=2 ∧ q%3=2 ∧ p≠r ∧ q≠r) :
    2+2*L.card+J.card ≤ S.card := by
  classical
  let U := J.image f
  have sub : U⊆S := by
    intro q h
    obtain ⟨j,jm,rfl⟩ := mem_image.mp h
    exact (single j jm).1
  have res {q : ℕ} (m : q∈U) : q%3=1 := by
    obtain ⟨j,jm,rfl⟩ := mem_image.mp m
    exact (single j jm).2.1
  have rout : r∉U := by
    intro rm
    obtain ⟨j,jm,e⟩ := mem_image.mp rm
    exact (single j jm).2.2 e
  let T := (S \ U).erase r
  have keep {q : ℕ} (m : q∈S) (qr : q≠r) (q2 : q%3=2) : q∈T :=
    mem_erase.mpr ⟨qr,mem_sdiff.mpr ⟨m,fun h => by have := res h; omega⟩⟩
  have small := EightMany.count (S:=T) (keep w rw'.symm (by decide)) odd cop (fun l lm => by
    obtain ⟨p,q,pm,qm,pp,qp,p2,q2,pw,qw,pq,pl,ql,pr,qr,pn,qn⟩ := sources l lm
    exact ⟨p,q,keep pm pn pr,keep qm qn qr,pp,qp,p2,q2,pw,qw,pq,pl,ql⟩)
  have rd : r∈S \ U := mem_sdiff.mpr ⟨named,rout⟩
  have c := card_erase_of_mem rd
  change 1+2*L.card ≤ ((S \ U).erase r).card at small
  rw [c,card_sdiff_of_subset sub,show U.card=J.card from card_image_of_injOn inj] at small
  omega

end EightWeighted
