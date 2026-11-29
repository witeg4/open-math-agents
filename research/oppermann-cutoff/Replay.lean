import Cube
import Root
namespace OppermannCube

def witness (x k d b : ℕ) : Bool :=
  let N:=x^2+d
  let M:=2^(k+1)
  let T:=(N-1)/M
  let P:=T/M
  let S:=T%M
  let D:=S^2-4*P
  decide (0<d ∧ d<x ∧ 1<N ∧ N<M^3 ∧ N=1+M*(M*P+S) ∧
    (P=0 ∨ S^2<4*P ∨ D.sqrt^2≠D) ∧ squares N b k+1=N)

theorem no_square {P S : ℕ}
    (test : P=0 ∨ S^2<4*P ∨ (S^2-4*P).sqrt^2≠S^2-4*P) :
    P=0 ∨ ¬∃ d : ℕ, S^2=4*P+d^2 := by
  rcases test with z|small|no
  · exact Or.inl z
  · right; rintro ⟨d,h⟩;omega
  · right
    rintro ⟨d,h⟩
    have eq : S^2-4*P=d^2 := by omega
    exact no (by rw [eq,Nat.sqrt_eq'])

theorem witness_sound {x k d b : ℕ} (ok : witness x k d b=true) :
    x^2<x^2+d ∧ x^2+d<x*(x+1) ∧ (x^2+d).Prime := by
  unfold witness at ok
  let N:=x^2+d
  let M:=2^(k+1)
  let P:=((N-1)/M)/M
  let S:=((N-1)/M)%M
  obtain ⟨p,ds,np,cap,enc,test,root⟩:=of_decide_eq_true ok
  refine ⟨by omega,by rw [Nat.mul_add,Nat.mul_one,←pow_two];omega,?_⟩
  have mp : 1<M := Nat.one_lt_pow (by omega) (by decide)
  apply prime_of_digits (N:=N) (M:=M) (P:=P) (S:=S) np mp cap enc (Nat.mod_lt _ (by omega)) _ (no_square test)
  intro q pq qd
  apply factor_class np pq qd _ root
  rintro rfl
  change 2∣N at qd
  have evenM : 2∣M := dvd_pow_self 2 (by omega : k+1≠0)
  have evenB := evenM.mul_right (M*P+S)
  change N=1+M*(M*P+S) at enc
  omega

def block (k x : ℕ) : List (ℕ×ℕ) → Bool
  | [] => true
  | (d,b)::rest => witness x k d b && block k (x+1) rest

theorem block_sound {k x : ℕ} {rows : List (ℕ×ℕ)} (ok : block k x rows=true) :
    ∀ j<rows.length, ∃ p : ℕ, (x+j)^2<p ∧ p<(x+j)*(x+j+1) ∧ p.Prime := by
  induction rows generalizing x with
  | nil => simp
  | cons row rest ih =>
    rcases row with ⟨d,b⟩
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro j hj
    cases j with
    | zero =>
      simp only [Nat.add_zero]
      exact ⟨x^2+d,witness_sound head⟩
    | succ j =>
      have more := ih tail j (by simpa using hj)
      simpa only [Nat.succ_eq_add_one,show x+1+j=x+(j+1) by omega] using more

end OppermannCube
