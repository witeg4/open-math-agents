import Paired

namespace EightBinaryCuts

theorem residue_coprime {N d : ℕ} (total : N%3=1) (rd : d%3=2) (dd : d∣N)
    (cop : d.Coprime (N/d)) :
    ∃ p q : ℕ,p.Prime ∧ q.Prime ∧ p%3=2 ∧ q%3=2 ∧ p∣N ∧ q∣N ∧ p≠q := by
  let c:=N/d
  have eqn : d*c=N := Nat.mul_div_cancel' dd
  have rc : c%3=2 := by rw [←eqn,Nat.mul_mod,rd] at total;omega
  obtain ⟨p,pp,pd,pr⟩ := EightPair.residue_prime rd
  obtain ⟨q,qp,qd,qr⟩ := EightPair.residue_prime rc
  refine ⟨p,q,pp,qp,pr,qr,pd.trans dd,qd.trans (Nat.div_dvd_of_dvd dd),?_⟩
  rintro rfl
  exact pp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd pd qd)

theorem cut {a l y d : ℕ} (u : a%32=16) (ol : Odd l)
    (occ : ∀ q : ℕ,q.Prime → q%3=2 → q∣2^a+1 → q=65537 ∨ q=y)
    (w2 : ¬65537∣(2^(16*l)+1)/65537)
    (wd : 65537∣2^(16*l)+1)
    (rN : ((2^(16*l)+1)/65537)%3=1)
    (rd : d%3=2) (dd : d∣(2^(16*l)+1)/65537)
    (cop : d.Coprime (((2^(16*l)+1)/65537)/d)) : ¬l∣a/16 := by
  rintro ⟨b,eb⟩
  have ao : Odd (a/16) := by rw [Nat.odd_iff];omega
  have bo : Odd b := by
    rw [Nat.odd_iff] at ol ao ⊢
    rw [eb,Nat.mul_mod,ol] at ao
    simpa using ao
  have edge := bo.nat_add_dvd_pow_add_pow ((2:ℕ)^(16*l)) 1
  have ea : (16*l)*b=a := by rw [mul_assoc,←eb];omega
  rw [one_pow,←pow_mul,ea] at edge
  have lift := (Nat.div_dvd_of_dvd wd).trans edge
  obtain ⟨p,q,pp,qp,pr,qr,pd,qd,ne⟩ := residue_coprime rN rd dd cop
  have pm := (occ p pp pr (pd.trans lift)).resolve_left (fun h => w2 (h ▸ pd))
  have qm := (occ q qp qr (qd.trans lift)).resolve_left (fun h => w2 (h ▸ qd))
  exact ne (pm.trans qm.symm)

end EightBinaryCuts
