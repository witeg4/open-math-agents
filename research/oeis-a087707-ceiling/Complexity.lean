import Words
namespace CeilingWords

theorem early_distinct {n J L : ℕ} (p : 0<n) (cap : 5^J*(n+1)≤3^(J+L)) :
    ∀ i j : ℕ, i<j → j≤J → ¬EqualWord L (g^[i] n) (g^[j] n) := by
  intro i j ij jJ
  have inc:=increasing p
  have high:=growth n J
  rw [pow_add] at cap
  have size : g^[J] n+1≤3^L := Nat.le_of_mul_le_mul_left (high.trans cap) (by positivity : 0<3^J)
  have le := inc.monotone jJ
  apply distinct (inc ij)
  change g^[j] n - g^[i] n < 3^L
  change g^[j] n ≤ g^[J] n at le
  omega

theorem finite_words {n J L : ℕ} (p : 0<n) (cap : 5^J*(n+1)≤3^(J+L))
    (avoid : ∀ k<J+L, (g^[k] n)%3≠0) :
    Function.Injective (fun i : Fin (J+1) => fun j : Fin L => decide ((g^[i.val+j.val] n)%3=2)) := by
  intro a b eq
  have notlt {a b : Fin (J+1)} (lt : a<b)
      (same : (fun j : Fin L => decide ((g^[a.val+j.val] n)%3=2)) =
              (fun j : Fin L => decide ((g^[b.val+j.val] n)%3=2))) : False := by
    apply early_distinct p cap a.val b.val lt (by omega)
    intro j hj
    have h := congrFun same ⟨j,hj⟩
    have da := avoid (a.val+j) (by omega)
    have db := avoid (b.val+j) (by omega)
    change decide ((g^[a.val+j] n)%3=2)=decide ((g^[b.val+j] n)%3=2) at h
    rw [decide_eq_decide] at h
    have ra : (g^[a.val+j] n)%3=(g^[b.val+j] n)%3 := by omega
    simpa only [Nat.add_comm a.val j,Nat.add_comm b.val j,Function.iterate_add_apply] using ra
  by_contra ne
  rcases lt_or_gt_of_ne ne with ab|ba
  · exact notlt ab eq
  · exact notlt ba eq.symm

end CeilingWords
