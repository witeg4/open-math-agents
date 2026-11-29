import OddCofactor
namespace OddSeedCofactor

/-- For the largest prime congruent to 2 modulo 3 dividing a, every one of
its prime-power layers has an order witness in n/(2^a+1). -/
theorem largest {n l k : ℕ} (hp : OddThreeBudget.Balanced n)
    (odd : Odd (padicValNat 2 n)) (one : n.factorization 3=1)
    (prime : l.Prime) (ol : Odd l) (rl : l%3=2)
    (div : l^(k+1) ∣ padicValNat 2 n)
    (maximal : ∀ q, q.Prime → q%3=2 → q∣padicValNat 2 n → q≤l) :
    ∃ q, q.Prime ∧ q%3=2 ∧ l^(k+1)<q ∧
      orderOf (-2 : ZMod q)=l^(k+1) ∧ q ∣ n/(2^(padicValNat 2 n)+1) := by
  obtain ⟨q,qp,rq,ord,hit⟩:=layer hp odd one prime ol rl div
  let : Fact q.Prime:=⟨qp⟩
  have pn:=pow_ne_zero (k+1) prime.ne_zero
  have nonzero : (-2 : ZMod q)≠0 := by
    intro z
    have h:=pow_orderOf_eq_one (-2 : ZMod q)
    rw [ord,z,zero_pow pn] at h
    exact zero_ne_one h
  have divides:=ZMod.orderOf_dvd_card_sub_one nonzero
  rw [ord] at divides
  have le:=Nat.le_of_dvd (by have:=qp.two_le; omega) divides
  have lt : l^(k+1)<q := by omega
  refine ⟨q,qp,rq,lt,ord,hit.resolve_left ?_⟩
  intro qa
  have := maximal q qp rq qa
  have lp : l≤l^(k+1) := by simpa using (Nat.pow_le_pow_right prime.pos (show 1≤k+1 by omega))
  omega
#print axioms largest
end OddSeedCofactor
