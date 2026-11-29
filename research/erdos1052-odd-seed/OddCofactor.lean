import OddLayerCharge

namespace OddSeedCofactor

/-- When precisely one copy of 3 divides the putative perfect number, each
residue-two layer either meets the exponent or persists outside the full seed. -/
theorem layer {n l k : ℕ} (hp : OddThreeBudget.Balanced n)
    (odd : Odd (padicValNat 2 n)) (one : n.factorization 3=1)
    (prime : l.Prime) (ol : Odd l) (rl : l%3=2)
    (div : l^(k+1) ∣ padicValNat 2 n) :
    ∃ q, q.Prime ∧ q%3=2 ∧ orderOf (-2 : ZMod q)=l^(k+1) ∧
      (q ∣ padicValNat 2 n ∨ q ∣ n/(2^(padicValNat 2 n)+1)) := by
  obtain ⟨q,qp,rq,ord,hit⟩:=OddLayerCharge.alternatives hp odd prime ol rl div
  refine ⟨q,qp,rq,ord,?_⟩
  rcases hit with qa|counts|rem
  · exact Or.inl qa
  · obtain ⟨mem,_,oq⟩:=Finset.mem_filter.mp counts
    have ev:=(OddThreeBudget.one_three hp odd one).2 q mem rq
    exact (Nat.not_odd_iff_even.mpr ev oq).elim
  · exact Or.inr rem
#print axioms layer
end OddSeedCofactor
