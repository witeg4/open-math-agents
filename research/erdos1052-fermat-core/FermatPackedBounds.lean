import FermatGraphPacking
import FermatPackedPrimes
import FermatProth

namespace FermatPackedBounds
open FermatGraphPacking FermatPackedPrimes FermatLucasTree Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem root_dvd {q t : ℕ} (big : 1<q) (v : FermatProth.residue q 2 t=q-1) :
    q∣2^(2^t)+1 := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [Nat.add_mod,←FermatProth.residue_correct,v,Nat.mod_eq_of_lt big,
    show q-1+1=q by omega,Nat.mod_self]

def cuts12 : Fin 5 → Finset ℕ := ![{3,239,3823,114689},
  {11,43801,26017793},
  {5,354259,708517,63766529},
  {7,13,10570788409,190274191361},
  {19,151,5737,77483921,1859614103,7438456411,1256132134125569}]

private theorem hit12_0 {c : ℕ} {S : Finset ℕ} (hc : c≠0)
    (g : Rules c (2^(2^12)+1) S) : ∃ p∈cuts12 0,p∈c.primeFactors := by
  by_contra! miss
  have off (p : ℕ) (pr : p.Prime) (m : p∈cuts12 0) : ¬p∣c :=
    fun dv => miss p m (Nat.mem_primeFactors.mpr ⟨pr,dv,hc⟩)
  have h114689 := g.root 114689 p114689 (off 114689 p114689 (by decide +kernel)) (root_dvd (by decide) (by decide +kernel))
  have h3823 := g.edge _ h114689 3823 p3823 (by decide) (off 3823 p3823 (by decide +kernel)) (by decide +kernel)
  have h239 := g.edge _ h3823 239 p239 (by decide) (off 239 p239 (by decide +kernel)) (by decide +kernel)
  exact off 3 p3 (by decide +kernel) (g.clash _ h114689 _ h239 (by decide) 3 p3 (by decide) (by decide +kernel) (by decide +kernel))

private theorem hit12_1 {c : ℕ} {S : Finset ℕ} (hc : c≠0)
    (g : Rules c (2^(2^12)+1) S) : ∃ p∈cuts12 1,p∈c.primeFactors := by
  by_contra! miss
  have off (p : ℕ) (pr : p.Prime) (m : p∈cuts12 1) : ¬p∣c :=
    fun dv => miss p m (Nat.mem_primeFactors.mpr ⟨pr,dv,hc⟩)
  have h26017793 := g.root 26017793 p26017793 (off 26017793 p26017793 (by decide +kernel)) (root_dvd (by decide) (by decide +kernel))
  have h43801 := g.edge _ h26017793 43801 p43801 (by decide) (off 43801 p43801 (by decide +kernel)) (by decide +kernel)
  exact off 11 p11 (by decide +kernel) (g.square _ h43801 11 p11 (by decide) (by decide +kernel))

private theorem hit12_2 {c : ℕ} {S : Finset ℕ} (hc : c≠0)
    (g : Rules c (2^(2^12)+1) S) : ∃ p∈cuts12 2,p∈c.primeFactors := by
  by_contra! miss
  have off (p : ℕ) (pr : p.Prime) (m : p∈cuts12 2) : ¬p∣c :=
    fun dv => miss p m (Nat.mem_primeFactors.mpr ⟨pr,dv,hc⟩)
  have h63766529 := g.root 63766529 p63766529 (off 63766529 p63766529 (by decide +kernel)) (root_dvd (by decide) (by decide +kernel))
  have h708517 := g.edge _ h63766529 708517 p708517 (by decide) (off 708517 p708517 (by decide +kernel)) (by decide +kernel)
  have h354259 := g.edge _ h708517 354259 p354259 (by decide) (off 354259 p354259 (by decide +kernel)) (by decide +kernel)
  exact off 5 p5 (by decide +kernel) (g.clash _ h63766529 _ h354259 (by decide) 5 p5 (by decide) (by decide +kernel) (by decide +kernel))

private theorem hit12_3 {c : ℕ} {S : Finset ℕ} (hc : c≠0)
    (g : Rules c (2^(2^12)+1) S) : ∃ p∈cuts12 3,p∈c.primeFactors := by
  by_contra! miss
  have off (p : ℕ) (pr : p.Prime) (m : p∈cuts12 3) : ¬p∣c :=
    fun dv => miss p m (Nat.mem_primeFactors.mpr ⟨pr,dv,hc⟩)
  have h190274191361 := g.root 190274191361 p190274191361 (off 190274191361 p190274191361 (by decide +kernel)) (root_dvd (by decide) (by decide +kernel))
  have h10570788409 := g.edge _ h190274191361 10570788409 p10570788409 (by decide) (off 10570788409 p10570788409 (by decide +kernel)) (by decide +kernel)
  have h13 := g.edge _ h10570788409 13 p13 (by decide) (off 13 p13 (by decide +kernel)) (by decide +kernel)
  exact off 7 p7 (by decide +kernel) (g.clash _ h10570788409 _ h13 (by decide) 7 p7 (by decide) (by decide +kernel) (by decide +kernel))

private theorem hit12_4 {c : ℕ} {S : Finset ℕ} (hc : c≠0)
    (g : Rules c (2^(2^12)+1) S) : ∃ p∈cuts12 4,p∈c.primeFactors := by
  by_contra! miss
  have off (p : ℕ) (pr : p.Prime) (m : p∈cuts12 4) : ¬p∣c :=
    fun dv => miss p m (Nat.mem_primeFactors.mpr ⟨pr,dv,hc⟩)
  have h1256132134125569 := g.root 1256132134125569 p1256132134125569 (off 1256132134125569 p1256132134125569 (by decide +kernel)) (root_dvd (by decide) (by decide +kernel))
  have h7438456411 := g.edge _ h1256132134125569 7438456411 p7438456411 (by decide) (off 7438456411 p7438456411 (by decide +kernel)) (by decide +kernel)
  have h1859614103 := g.edge _ h7438456411 1859614103 p1859614103 (by decide) (off 1859614103 p1859614103 (by decide +kernel)) (by decide +kernel)
  have h77483921 := g.edge _ h1859614103 77483921 p77483921 (by decide) (off 77483921 p77483921 (by decide +kernel)) (by decide +kernel)
  have h5737 := g.edge _ h77483921 5737 p5737 (by decide) (off 5737 p5737 (by decide +kernel)) (by decide +kernel)
  have h151 := g.edge _ h5737 151 p151 (by decide) (off 151 p151 (by decide +kernel)) (by decide +kernel)
  exact off 19 p19 (by decide +kernel) (g.clash _ h5737 _ h151 (by decide) 19 p19 (by decide) (by decide +kernel) (by decide +kernel))

theorem index12 {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (ind : a.factorization 2=12) (primes : ∀ p∈S,p.Prime ∧ p≠2)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p)) : 5≤c.primeFactors.card := by
  have g := fermat_rules ha hc ind primes bal
  apply cut_count (cuts12)
  · intro i
    fin_cases i
    · exact hit12_0 hc.pos.ne' g
    · exact hit12_1 hc.pos.ne' g
    · exact hit12_2 hc.pos.ne' g
    · exact hit12_3 hc.pos.ne' g
    · exact hit12_4 hc.pos.ne' g
  · decide +kernel

#print axioms index12

def cuts19 : Fin 3 → Finset ℕ := ![{3,3467,70525124609},
  {5,149,161682554881,323365109761,646730219521},
  {17,577,1153,37590055514133754286524446080499713}]

private theorem hit19_0 {c : ℕ} {S : Finset ℕ} (hc : c≠0)
    (g : Rules c (2^(2^19)+1) S) : ∃ p∈cuts19 0,p∈c.primeFactors := by
  by_contra! miss
  have off (p : ℕ) (pr : p.Prime) (m : p∈cuts19 0) : ¬p∣c :=
    fun dv => miss p m (Nat.mem_primeFactors.mpr ⟨pr,dv,hc⟩)
  have h70525124609 := g.root 70525124609 p70525124609 (off 70525124609 p70525124609 (by decide +kernel)) (root_dvd (by decide) (by decide +kernel))
  have h3467 := g.edge _ h70525124609 3467 p3467 (by decide) (off 3467 p3467 (by decide +kernel)) (by decide +kernel)
  exact off 3 p3 (by decide +kernel) (g.clash _ h70525124609 _ h3467 (by decide) 3 p3 (by decide) (by decide +kernel) (by decide +kernel))

private theorem hit19_1 {c : ℕ} {S : Finset ℕ} (hc : c≠0)
    (g : Rules c (2^(2^19)+1) S) : ∃ p∈cuts19 1,p∈c.primeFactors := by
  by_contra! miss
  have off (p : ℕ) (pr : p.Prime) (m : p∈cuts19 1) : ¬p∣c :=
    fun dv => miss p m (Nat.mem_primeFactors.mpr ⟨pr,dv,hc⟩)
  have h646730219521 := g.root 646730219521 p646730219521 (off 646730219521 p646730219521 (by decide +kernel)) (root_dvd (by decide) (by decide +kernel))
  have h323365109761 := g.edge _ h646730219521 323365109761 p323365109761 (by decide) (off 323365109761 p323365109761 (by decide +kernel)) (by decide +kernel)
  have h161682554881 := g.edge _ h323365109761 161682554881 p161682554881 (by decide) (off 161682554881 p161682554881 (by decide +kernel)) (by decide +kernel)
  have h149 := g.edge _ h161682554881 149 p149 (by decide) (off 149 p149 (by decide +kernel)) (by decide +kernel)
  exact off 5 p5 (by decide +kernel) (g.square _ h149 5 p5 (by decide) (by decide +kernel))

private theorem hit19_2 {c : ℕ} {S : Finset ℕ} (hc : c≠0)
    (g : Rules c (2^(2^19)+1) S) : ∃ p∈cuts19 2,p∈c.primeFactors := by
  by_contra! miss
  have off (p : ℕ) (pr : p.Prime) (m : p∈cuts19 2) : ¬p∣c :=
    fun dv => miss p m (Nat.mem_primeFactors.mpr ⟨pr,dv,hc⟩)
  have h37590055514133754286524446080499713 := g.root 37590055514133754286524446080499713 p37590055514133754286524446080499713 (off 37590055514133754286524446080499713 p37590055514133754286524446080499713 (by decide +kernel)) (root_dvd (by decide) (by decide +kernel))
  have h1153 := g.edge _ h37590055514133754286524446080499713 1153 p1153 (by decide) (off 1153 p1153 (by decide +kernel)) (by decide +kernel)
  have h577 := g.edge _ h1153 577 p577 (by decide) (off 577 p577 (by decide +kernel)) (by decide +kernel)
  exact off 17 p17 (by decide +kernel) (g.square _ h577 17 p17 (by decide) (by decide +kernel))

theorem index19 {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (ind : a.factorization 2=19) (primes : ∀ p∈S,p.Prime ∧ p≠2)
    (bal : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*
      (∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p)) : 3≤c.primeFactors.card := by
  have g := fermat_rules ha hc ind primes bal
  apply cut_count (cuts19)
  · intro i
    fin_cases i
    · exact hit19_0 hc.pos.ne' g
    · exact hit19_1 hc.pos.ne' g
    · exact hit19_2 hc.pos.ne' g
  · decide +kernel

#print axioms index19

end FermatPackedBounds
