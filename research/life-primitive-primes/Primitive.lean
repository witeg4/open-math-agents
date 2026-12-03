import Mathlib

namespace LifePrimitive

/-- A nontrivial divisor coprime to the product of earlier terms provides a new
prime divisor. There is no need to factor the term or the certified divisor. -/
theorem primitive_of_coprime_factor (a : ℕ → ℕ) {i r : ℕ} (hr : 1 < r)
    (divides : r ∣ a i) (cop : r.Coprime (∏ j ∈ Finset.range i, a j)) :
    ∃ p, p.Prime ∧ p ∣ a i ∧ ∀ j < i, ¬p ∣ a j := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
  refine ⟨p,hp,hpr.trans divides,?_⟩
  intro j hj hd
  have hist := hd.trans (Finset.dvd_prod_of_mem a (Finset.mem_range.mpr hj))
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpr,hist⟩) cop

/-- The parity of three inputs is one on populations one and three; subtracting
the triple intersection leaves just population one. -/
def next (a : ℕ) : ℕ :=
  (a ^^^ (a <<< 1) ^^^ (a <<< 2)) - (a &&& (a <<< 1) &&& (a <<< 2))

def generation : ℕ → ℕ
  | 0 => 15
  | n+1 => next (generation n)

def history : ℕ → ℕ
  | 0 => 1
  | n+1 => history n * generation n

theorem history_eq (i : ℕ) : history i = ∏ j ∈ Finset.range i, generation j := by
  induction i with
  | zero => simp [history]
  | succ i ih => rw [history, ih, Finset.prod_range_succ]

private def factors : Array ℕ := #[
  15, 11, 7, 17,
  83, 59, 19469, 16297,
  3917, 733387, 1667503, 105373,
  27044639, 37530767, 1278613261, 3218076667,
  1383933907, 622863223, 327133342477, 823917893627,
  5315022030173, 12282890648267, 83758304746253, 211008164276219,
  1840951425727, 3143142253177547, 7146340967048111, 53996368257439739,
  116108489245677343, 114996115614217757, 5489187385154493197, 107198859931282043,
  89159263035814401373, 205988642246617639627, 281005401426445555049, 3538700406099400808443,
  22827845794355191219549, 94373190725297042981, 359739179600360748636941, 36250926575320786967347,
  5843144536725590068516189, 642842532340358850139999, 2790300066822606376598893, 21082966879475331638906321,
  1496046492113608378126697821, 3457331888844770422458514123, 216292479820590610194325793, 1381246792653291134578573169,
  382936118868135615900119553373, 884714481753624325847173999307, 2011515015224239814913589568431, 2783117105812148363777521679,
  760037605612746406027603515101, 32368477169362686909541182617117, 309013602297368569174970200180073, 90521246566545653094960354279281,
  1930470360833533637872105022883473, 5270976428096557709060936995764289, 15819206743720078727942089283277077, 23164120599328510391894330485264241,
  173661371807342523113447582844612313, 14849127393643620367229963923733445323, 33752544955233188098726969348955927471, 456339215561083480242278258352504821
]
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem first_sixty_four (i : Fin 64) :
    ∃ p, p.Prime ∧ p ∣ generation i ∧ ∀ j < (i : ℕ), ¬p ∣ generation j := by
  have cert : ∀ j : Fin 64, let r := factors[j.val]!
    1 < r ∧ r ∣ generation j.val ∧ r.Coprime (history j.val) := by decide +kernel
  obtain ⟨hr, hd, hc⟩ := cert i
  exact primitive_of_coprime_factor generation hr hd ((history_eq _).symm ▸ hc)

end LifePrimitive
