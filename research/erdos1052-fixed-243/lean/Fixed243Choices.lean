import Fixed243Search
import Mathlib.Tactic

/-! Inclusion of any prescribed sublist of true dyadic candidates in the search. -/
namespace Fixed243Choices
open Fixed243Search

abbrev Pair := ℕ × ℕ

theorem enlarge (L : ℕ) (labels : List ℕ) {l r : List Pair} (sub : l.Sublist r)
    (av n d : ℕ) (news : List ℕ) :
    choices L labels l av news n d ⊆ choices L labels r av news n d := by
  induction sub generalizing av n d news with
  | slnil => exact fun _ h => h
  | @cons l₁ l₂ a hs ih =>
    rcases a with ⟨q,h⟩
    by_cases excess : 122*n≥243*d
    · cases l₁ <;> simp [choices,excess]
    · simp only [choices,if_neg excess]
      exact fun s hmem => List.mem_append_left _ (ih _ _ _ _ hmem)
  | cons_cons a hs ih =>
    rcases a with ⟨q,h⟩
    by_cases excess : 122*n≥243*d
    · simp [choices,excess]
    simp only [choices,if_neg excess]
    split
    · intro s mem
      rcases List.mem_append.mp mem with m|m
      · exact List.mem_append_left _ (ih _ _ _ _ m)
      · exact List.mem_append_right _ (ih _ _ _ _ m)
    · simpa using ih av n d news

def pay (s : List Pair) := (s.map Prod.snd).prod
def tops (s : List Pair) := (s.map Prod.fst).prod
def nums (s : List Pair) := (s.map (fun z => z.1+1)).prod

theorem tops_le (s : List Pair) : tops s≤nums s := by
  induction s with
  | nil => simp [tops,nums]
  | cons a s ih => exact Nat.mul_le_mul (Nat.le_succ _) ih

theorem prefix_fits (s : List Pair) {n d : ℕ}
    (lower : 122*(n*nums s)<243*(d*tops s)) : 122*n<243*d := by
  apply Nat.lt_of_mul_lt_mul_right
  calc
    (122*n)*tops s ≤ (122*n)*nums s := Nat.mul_le_mul_left _ (tops_le s)
    _ < (243*d)*tops s := by simpa only [Nat.mul_assoc] using lower

def result (labels : List ℕ) (s : List Pair) (av : ℕ) (news : List ℕ) (n d : ℕ) : State :=
  ⟨(unused labels (av/pay s)).1 ++ (s.map Prod.fst).reverse ++ news,n*nums s,d*tops s⟩

theorem all_take (L : ℕ) (labels : List ℕ) (s : List Pair) (av : ℕ) (news : List ℕ) (n d : ℕ)
    (charge : pay s ∣ av) (pos : ∀ v∈s,0<v.2)
    (lower : 122*(n*nums s)<243*(d*tops s))
    (left : (unused labels (av/pay s)).2=1)
    (upper : upperPass (2*L) (result labels s av news n d)=true) :
    result labels s av news n d ∈ choices L labels s av news n d := by
  induction s generalizing av news n d with
  | nil =>
    simp [result,choices,pay,tops,nums] at lower left upper ⊢
    simp [lower,left,upper]
  | cons pair s ih =>
    rcases pair with ⟨p,h⟩
    have not_over := (prefix_fits ((p,h)::s) lower).not_ge
    have hp : 0<h := pos (p,h) (by simp)
    change h*pay s∣av at charge
    have hv : h∣av := (dvd_mul_right h _).trans charge
    have ct : pay s∣av/h := by
      obtain ⟨j,hj⟩ := charge
      rw [hj,Nat.mul_assoc,Nat.mul_div_cancel_left _ hp]
      exact dvd_mul_right _ _
    have divide : av/h/pay s=av/pay ((p,h)::s) := by
      rw [Nat.div_div_eq_div_mul]; rfl
    have eqn : result labels s (av/h) (p::news) (n*(p+1)) (d*p)
        = result labels ((p,h)::s) av news n d := by
      simp [result,divide,nums,tops,List.append_assoc,Nat.mul_assoc]
    have newlower : 122*(n*(p+1)*nums s)<243*(d*p*tops s) := by
      simpa [nums,tops,Nat.mul_assoc] using lower
    have found := ih (av/h) (p::news) (n*(p+1)) (d*p) ct
      (fun v hm => pos v (by simp [hm])) newlower (divide ▸ left) (eqn ▸ upper)
    rw [←eqn,choices,if_neg not_over,if_pos (Nat.mod_eq_zero_of_dvd hv)]
    exact List.mem_append_right _ found

#print axioms enlarge
#print axioms all_take
end Fixed243Choices
