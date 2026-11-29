import OddLayer
import ThreeAdicBalance

namespace OddLayerCharge

/-- An order witness meets the exponent, contributes to the valuation at three, or survives outside the seed. -/
theorem alternatives {n l k : ℕ} (hp : OddThreeBudget.Balanced n)
    (odd : Odd (padicValNat 2 n))
    (prime : l.Prime) (ol : Odd l) (rl : l%3=2)
    (div : l^(k+1) ∣ padicValNat 2 n) :
    ∃ q, q.Prime ∧ q%3=2 ∧ orderOf (-2 : ZMod q)=l^(k+1) ∧
      (q ∣ padicValNat 2 n ∨ q ∈ OddThreeBudget.contributing n ∨ q ∣ n/(2^(padicValNat 2 n)+1)) := by
  let a:=padicValNat 2 n
  let d:=l^(k+1)
  obtain ⟨v,av⟩ : ∃ v, a=d*v := div
  change Odd a at odd
  have ov : Odd v := (Nat.odd_mul.mp (av ▸ odd)).2
  obtain ⟨q,qp,rq,dq,order,vodd⟩ := OddSeedLayer.layer_with_parity l k prime rl ol
  refine ⟨q,qp,rq,order,?_⟩
  by_cases qa : q∣a
  · exact Or.inl qa
  right
  have seed := OddThreeBudget.seed_divides hp odd
  change 2^a+1∣n at seed
  have step : 2^d+1∣2^a+1 := by
    simpa only [av,pow_mul,one_pow] using ov.nat_add_dvd_pow_add_pow (2^d) 1
  have qs := dq.trans step
  have qn := qs.trans seed
  have q2 : q≠2 := by
    rintro rfl
    have dp : d≠0 := pow_ne_zero _ prime.ne_zero
    have de : 2∣2^d := dvd_pow_self _ dp
    exact (by decide : ¬2∣1) ((Nat.dvd_add_iff_right de).mpr dq)
  have mem := Finset.mem_erase.mpr ⟨q2,Nat.mem_primeFactors.mpr ⟨qp,qn,hp.2.ne'⟩⟩
  by_cases oq : Odd (n.factorization q)
  · exact Or.inl (Finset.mem_filter.mpr ⟨mem,rq,oq⟩)
  right
  have totalEven:=Nat.not_odd_iff_even.mp oq
  have nv : ¬q∣v := fun h => qa (av ▸ h.trans (dvd_mul_left v d))
  have nx : ¬q∣2^d := fun h => qp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr dq)
  let : Fact q.Prime := ⟨qp⟩
  have lte : (2^a+1 : ℕ).factorization q=(2^d+1 : ℕ).factorization q := by
    simpa only [av,pow_mul,Nat.factorization_def _ qp,one_pow,padicValNat.eq_zero_of_not_dvd nv,
      add_zero] using (padicValNat.pow_add_pow (x:=2^d) (y:=1) (qp.odd_of_ne_two q2) dq nx ov)
  have so : Odd ((2^a+1 : ℕ).factorization q) := by rw [lte]; exact vodd
  have split : (2^a+1)*(n/(2^a+1))=n := Nat.mul_div_cancel' seed
  have nz : n/(2^a+1)≠0 := by intro h; rw [h,mul_zero] at split; exact hp.2.ne' split.symm
  by_contra no
  have vq := congrArg (fun u : ℕ => u.factorization q) split
  rw [Nat.factorization_mul (Nat.succ_ne_zero _) nz,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd no,add_zero] at vq
  exact (Nat.not_odd_iff_even.mpr totalEven) (vq ▸ so)
#print axioms alternatives
end OddLayerCharge
