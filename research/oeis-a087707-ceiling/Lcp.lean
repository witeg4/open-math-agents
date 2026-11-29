import Words
namespace CeilingWords

theorem lifting {L x q : ℕ} : EqualWord L x (x+3^L*q) := by
  induction L generalizing x q with
  | zero => intro j hj; omega
  | succ L ih =>
    intro j hj
    have eq : x+3^(L+1)*q=x+3*(3^L*q) := by rw [pow_succ];ring
    cases j with
    | zero => simp only [Function.iterate_zero_apply,eq];omega
    | succ j =>
      have st : g (x+3^(L+1)*q)=g x+3^L*(5*q) := by
        rw [eq,show 3^L*(5*q)=5*(3^L*q) by ring]
        generalize 3^L*q=k
        unfold g
        omega
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,st]
      exact ih (x:=g x) (q:=5*q) j (by omega)

theorem equal_iff {L x y : ℕ} (xy : x≤y) : EqualWord L x y ↔ 3^L∣y-x := by
  refine ⟨separation xy,?_⟩
  rintro ⟨q,h⟩
  rw [show y=x+3^L*q by omega]
  exact lifting

theorem exactly {x y : ℕ} (xy : x<y) :
    EqualWord (padicValNat 3 (y-x)) x y ∧
      (g^[padicValNat 3 (y-x)] x)%3≠(g^[padicValNat 3 (y-x)] y)%3 := by
  have agree := (equal_iff xy.le).mpr (pow_padicValNat_dvd (p:=3) (n:=y-x))
  refine ⟨agree,?_⟩
  intro extra
  apply pow_succ_padicValNat_not_dvd (p:=3) (by omega : y-x≠0)
  apply (equal_iff xy.le).mp
  intro j hj
  by_cases lt : j<padicValNat 3 (y-x)
  · exact agree j lt
  · obtain rfl : j=padicValNat 3 (y-x) := by omega
    exact extra

end CeilingWords
