import Cofactors

namespace WindowProgression
open Nat Finset

-- Kummer carry formulation used in Salofe's event proof #41144.
theorem carries (p n : ℕ) (hp : p.Prime) :
    padicValNat p (Nat.centralBinom n) =
      ((Ico 1 (2*n+1)).filter (fun j => p^j≤2*(n%p^j))).card := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : n≤2*n)
      (lt_of_le_of_lt (Nat.log_le_self p (2*n)) (Nat.lt_succ_self _))]
  congr 1
  apply filter_congr
  intro j _
  rw [show 2*n-n=n by omega,two_mul]

theorem reflection {p t n b k : ℕ} (pr : p.Prime) (bp : 0<b) (kn : k<n)
    (small : b+k<p^t) (hit : p^t∣n+b) :
    (n.descFactorial (k+1)).factorization p=∑ i∈range (k+1),padicValNat p (b+i) := by
  rw [WindowDemand.demand _ _ _ pr kn]
  apply sum_congr rfl
  intro i im
  have ik : i≤k := by have := mem_range.mp im;omega
  apply WindowDemand.equal_from_powers (t:=t) pr (by omega) (by omega) (by omega)
  intro j jt
  have z : p^j∣(n-i)+(b+i) := by
    rw [show n-i+(b+i)=n+b by omega]
    exact (pow_dvd_pow p jt).trans hit
  constructor
  · intro h;exact (Nat.dvd_add_iff_right h).mpr z
  · intro h;rw [Nat.add_comm] at z;exact (Nat.dvd_add_iff_right h).mpr z

theorem reflected_carries {p n b h d : ℕ} (pr : p.Prime) (bp : 0<b) (bn : b≤n)
    (hp : 0<h) (room : 2*b≤p^h) (hit : p^(h+d)∣n+b) :
    d ≤ padicValNat p (centralBinom n) := by
  rw [carries _ _ pr]
  have inc : Ico h (h+d) ⊆ (Ico 1 (2*n+1)).filter (fun j => p^j≤2*(n%p^j)) := by
    intro j jm
    obtain ⟨lo,hi⟩ := mem_Ico.mp jm
    have lift := (pow_dvd_pow p (by omega : j≤h+d)).trans hit
    have cap := Nat.le_of_dvd (by omega : 0<n+b) lift
    have size := Nat.pow_le_pow_right pr.pos lo
    have grow := (Nat.lt_two_pow_self (n:=j)).trans_le (Nat.pow_le_pow_left pr.two_le j)
    have eqn : (n+b)%(p^j)=0 := Nat.mod_eq_zero_of_dvd lift
    have rem : n ≡ p^j-b [MOD p^j] := by
      apply Nat.ModEq.add_right_cancel' b
      rw [Nat.sub_add_cancel (by omega : b≤p^j)]
      change (n+b)%(p^j)=(p^j)%(p^j)
      simpa using eqn
    have r : n%p^j=p^j-b := by
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt (by omega : p^j-b<p^j)] using rem
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  have z:=card_le_card inc
  simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using z

/-- A subprogression in every residue class, with explicit valuation slack d. -/
theorem progression {S : Finset ℕ} (pr : ∀ p∈S,p.Prime) (k b M d : ℕ)
    (bp : 0<b) (mp : 0<M) :
    ∃ L : ℕ, 0<L ∧ M∣L ∧ ∀ n : ℕ,k<n → b≤n → L∣n+b →
      ∀ p∈S,(n.descFactorial (k+1)).factorization p+d ≤ (centralBinom n).factorization p := by
  let h := fun p : ℕ => Nat.log p (2*b+k)+1
  let v := fun p : ℕ => ∑ i∈range (k+1),padicValNat p (b+i)
  let f := fun p : ℕ => p^(h p+(v p+d))
  let L:=M*(∏ p∈S,f p)
  have pos : 0<L := Nat.mul_pos mp (prod_pos (fun p pm => pow_pos (pr p pm).pos _))
  refine ⟨L,pos,dvd_mul_right ..,?_⟩
  intro n kn bn hit p pm
  have pp:=pr p pm
  have one : p^(h p+(v p+d))∣n+b :=
    (dvd_prod_of_mem f pm).trans ((dvd_mul_left (∏ p∈S,f p) M).trans hit)
  have H : 2*b+k < p^h p := Nat.lt_pow_succ_log_self pp.one_lt _
  have R := Nat.pow_le_pow_right pp.pos (show h p ≤ h p+(v p+d) by omega)
  have demand := reflection (k:=k) pp bp kn (by omega : b+k<p^(h p+(v p+d))) one
  have paid := reflected_carries pp bp bn (by dsimp [h];omega : 0<h p) (by omega : 2*b≤p^h p) one
  rw [demand,Nat.factorization_def _ pp]
  exact paid

end WindowProgression
