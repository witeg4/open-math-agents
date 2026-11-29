import LucasChecks

namespace TwoCorePrimeTable

structure Entry where
  p : ℕ
  a : ℕ
  factors : List (ℕ × ℕ)
deriving Inhabited

def marked (cut size : ℕ) (atIndex : ℕ → Entry) (slot : ℕ → ℕ) (p : ℕ) : Bool :=
  if p≤cut then decide p.Prime else decide (slot p<size ∧ (atIndex (slot p)).p=p)

/-- Squaring with structural fuel allows all closed checks to reduce in the kernel. -/
def modular (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 1%p
  | fuel+1,a,n =>
    let b := modular p fuel (a*a%p) (n/2)
    if n%2=1 then a*b%p else b

theorem modular_eq (p fuel a n : ℕ) (hn : n<2^fuel) : modular p fuel a n=a^n%p := by
  induction fuel generalizing a n with
  | zero =>
    have nz : n=0 := by simpa using hn
    subst n
    simp [modular]
  | succ f ih =>
    rw [pow_succ] at hn
    simp only [modular,ih _ _ (by omega : n/2<2^f)]
    have eqn : ((a*a%p)^(n/2))%p=(a^(2*(n/2)))%p := by
      rw [←Nat.pow_mod,←pow_two,←pow_mul]
    rw [eqn]
    split
    next odd =>
      conv_rhs => rw [show n=2*(n/2)+1 by omega,pow_succ]
      rw [Nat.mul_mod a,Nat.mod_mod,←Nat.mul_mod,Nat.mul_comm a]
    next even =>
      have same : 2*(n/2)=n := by omega
      rw [same]

def power (p n a : ℕ) := modular p (n.log2+1) a n

theorem power_eq (p n a : ℕ) : power p n a=TernaryLucas.modAux p n a := by
  rw [power,modular_eq _ _ _ _ Nat.lt_log2_self,TernaryLucas.modular]

def valid (P : ℕ → Bool) (e : Entry) : Bool :=
  decide (1<e.p) && decide ((e.factors.map (fun v => v.1^v.2)).prod=e.p-1) &&
    e.factors.all (fun v => decide (v.1<e.p) && P v.1) &&
    decide (power e.p (e.p-1) e.a=1) &&
    e.factors.all (fun v => decide (power e.p ((e.p-1)/v.1) e.a≠1))

theorem sound (cut size : ℕ) (atIndex : ℕ → Entry) (slot : ℕ → ℕ)
    (checked : ∀ i<size,valid (marked cut size atIndex slot) (atIndex i)=true) :
    ∀ p,marked cut size atIndex slot p=true → p.Prime := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro accepted
    unfold marked at accepted
    split at accepted
    · exact of_decide_eq_true accepted
    · obtain ⟨hi,eqn⟩ := of_decide_eq_true accepted
      let e := atIndex (slot p)
      have same : e.p=p := eqn
      have ok := checked (slot p) hi
      change valid _ e=true at ok
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,power_eq] at ok
      obtain ⟨⟨⟨⟨big,fs⟩,smaller⟩,one⟩,rest⟩ := ok
      rw [←same]
      refine TernaryLucas.check big e.factors fs ?_ one ?_
      · intro v hv
        obtain ⟨lt,m⟩ := smaller v hv
        exact ih v.1 (lt.trans_eq same) m
      · exact List.all_eq_true.mpr (fun v hv => decide_eq_true (rest v hv))

#print axioms sound
end TwoCorePrimeTable
