import Complexity
namespace CeilingWords

theorem bernoulli (L : ℕ) : 25^L*(25+2*L) ≤ 25*27^L := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    have c : 25*(25+2*(L+1)) ≤ 27*(25+2*L) := by omega
    rw [pow_succ,pow_succ]
    calc
      _ = 25^L*(25*(25+2*(L+1))) := by ring
      _ ≤ 25^L*(27*(25+2*L)) := Nat.mul_le_mul_left _ c
      _ = 27*(25^L*(25+2*L)) := by ring
      _ ≤ 27*(25*27^L) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem double_cap {n L : ℕ} (threshold : 25*n≤2*L) :
    5^(2*L)*(n+1)≤3^(2*L+L) := by
  have h:=bernoulli L
  have hl : 25*(n+1)≤25+2*L := by omega
  have p := Nat.mul_le_mul_left (25^L) hl
  have c : 25*(25^L*(n+1))≤25*27^L := by
    calc
      _ = 25^L*(25*(n+1)) := by ring
      _ ≤ _ := p.trans h
  have eq : 2*L+L=3*L := by omega
  rw [eq,pow_mul,pow_mul]
  exact Nat.le_of_mul_le_mul_left c (by decide : 0<25)

theorem at_least_double {n L : ℕ} (pn : 0<n) (threshold : 25*n≤2*L)
    (avoid : ∀ k<2*L+L, (g^[k] n)%3≠0) :
    Function.Injective (fun i : Fin (2*L+1) => fun j : Fin L => decide ((g^[i.val+j.val] n)%3=2)) :=
  finite_words pn (double_cap threshold) avoid

end CeilingWords
