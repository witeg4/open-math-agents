import LucasChecks
import Mathlib.Data.Nat.Prime.Factorial

namespace TwoCorePrimeTable

structure Entry where
  p : ℕ
  a : ℕ
  factors : List (ℕ × ℕ)
deriving Inhabited

def factorialBound : ℕ := 651882155326212417858147094237849542681860050212687135153517004038579013464728372119714602035004329466671572234845662510945166715997461762829722280970763586242215464697433513556842598937613152329728175025413688250237120666642182317870874022832174244983688993647106238831233625782334877590402070459102730430482577279254078711903789731062343047343050779911483314816506438268353868865512587825898442110487885948281897047501734653470476262470504898746699111962581109334906090985613083911047771291275517834988599582251798203333202665444224285464309335915638963608764271360748497246617600000000000000000000000000000000000000000000000000000000000000000000000000000

theorem factorial_value : factorialBound=Nat.factorial 317 := by decide +kernel

def trial (p : ℕ) : Bool :=
  if p≤317 then decide p.Prime else decide (p≤100000 ∧ Nat.gcd p factorialBound=1)

theorem trial_sound {p : ℕ} (ok : trial p=true) : p.Prime := by
  unfold trial at ok
  split at ok
  · exact of_decide_eq_true ok
  · rename_i big
    obtain ⟨bound,one⟩ := of_decide_eq_true ok
    by_contra bad
    let q:=p.minFac
    have qp : q.Prime := Nat.minFac_prime (by omega)
    have sq : q^2≤p := Nat.minFac_sq_le_self (by omega) bad
    have small : q≤317 := by
      by_contra! h
      have hh := Nat.pow_le_pow_left (show 318≤q by omega) 2
      norm_num at hh
      omega
    have divides : q∣factorialBound := factorial_value ▸ qp.dvd_factorial.mpr small
    exact qp.not_dvd_one (one ▸ Nat.dvd_gcd (Nat.minFac_dvd _) divides)

theorem trial_prime {p : ℕ} (hp : p.Prime) (bound : p≤100000) : trial p=true := by
  unfold trial
  split
  · exact decide_eq_true hp
  · rename_i high
    apply decide_eq_true
    refine ⟨bound,?_⟩
    change p.Coprime factorialBound
    apply hp.coprime_iff_not_dvd.mpr
    rw [factorial_value]
    exact fun div => high (hp.dvd_factorial.mp div)

def marked (cut size : ℕ) (atIndex : ℕ → Entry) (slot : ℕ → ℕ) (p : ℕ) : Bool :=
  if p≤cut then trial p else decide (slot p<size ∧ (atIndex (slot p)).p=p)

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
    · exact trial_sound accepted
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
