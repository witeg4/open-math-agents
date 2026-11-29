import PrimeTable
import ProthRule
import Ledger

namespace CrossIndices
open CrossProth TwoCoreLedger

theorem seed_mem {n w z p t : ℕ} (m : Model n w z) (pp : p.Prime) (po : p≠2)
    (seed : Nat.fermatNumber t∣2*n) (mod : (TernaryLucas.modAux p (2^t) 2+1)%p=0) :
    p∈n.primeFactors :=
  odd_enters m pp po ((divides_of_check mod).trans seed)

theorem forbidden {n w z p q : ℕ} (m : Model n w z) (pm : p∈n.primeFactors)
    (qp : q.Prime) (qo : q≠2) (div : q∣component n p) (lo : q<2100)
    (bad : ¬(q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) : False := by
  have qm := odd_enters m qp qo (div.trans (component_dvd m pm))
  exact bad ((m.below q qp (Nat.dvd_of_mem_primeFactors qm) lo).resolve_left qo)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem avoid21 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 21∣2*n) : False := by
  have pp : Nat.Prime 4485296422913 :=
    proth (k:=534689) (m:=22) (a:=3) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (by omega) xm
  have bad : 3∣component n 4485296422913 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=3) (by decide) bad
theorem avoid23 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 23∣2*n) : False := by
  have pp : Nat.Prime 167772161 :=
    proth (k:=5) (m:=24) (a:=3) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (by omega) xm
  have bad : 3∣component n 167772161 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=3) (by decide) bad
theorem avoid25 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 25∣2*n) : False := by
  have pp : Nat.Prime 25991531462657 :=
    proth (k:=48413) (m:=28) (a:=3) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (by omega) xm
  have bad : 3∣component n 25991531462657 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=3) (by decide) bad
theorem avoid26 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 26∣2*n) : False := by
  have pp : Nat.Prime 76861124116481 :=
    proth (k:=143165) (m:=28) (a:=3) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (by omega) xm
  have bad : 3∣component n 76861124116481 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=3) (by decide) bad
theorem avoid27 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 27∣2*n) : False := by
  have pp : Nat.Prime 151413703311361 :=
    proth (k:=141015) (m:=29) (a:=11) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 151413703311361%3≠2) (e.symm ▸ zr)) xm
  have bad : 179∣component n 151413703311361 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 179) (by decide) bad (by decide) (by decide)
theorem avoid30 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 30∣2*n) : False := by
  have pp : Nat.Prime 640126220763137 :=
    proth (k:=149041) (m:=31) (a:=3) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (by omega) xm
  have bad : 3∣component n 640126220763137 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=3) (by decide) bad
theorem avoid36 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 36∣2*n) : False := by
  have pp : Nat.Prime 2748779069441 :=
    proth (k:=5) (m:=38) (a:=3) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (by omega) xm
  have bad : 3∣component n 2748779069441 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=3) (by decide) bad
theorem avoid38 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 38∣2*n) : False := by
  have pp : Nat.Prime 6597069766657 :=
    proth (k:=3) (m:=40) (a:=5) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 6597069766657%3≠2) (e.symm ▸ zr)) xm
  have bad : 7∣component n 6597069766657 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=7) (by decide) bad
theorem avoid39 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 39∣2*n) : False := by
  have pp : Nat.Prime 46179488366593 :=
    proth (k:=21) (m:=40) (a:=5) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 46179488366593%3≠2) (e.symm ▸ zr)) xm
  have bad : 11∣component n 46179488366593 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 11) (by decide) bad (by decide) (by decide)
theorem avoid42 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 42∣2*n) : False := by
  have pp : Nat.Prime 1529992420282859521 :=
    proth (k:=43485) (m:=44) (a:=11) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 1529992420282859521%3≠2) (e.symm ▸ zr)) xm
  have bad : 11∣component n 1529992420282859521 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 11) (by decide) bad (by decide) (by decide)
theorem avoid43 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 43∣2*n) : False := by
  have pp : Nat.Prime 7482850493766970889994241 :=
    proth (k:=212675402445) (m:=44) (a:=7) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 7482850493766970889994241%3≠2) (e.symm ▸ zr)) xm
  have bad : 43∣component n 7482850493766970889994241 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 43) (by decide) bad (by decide) (by decide)
theorem avoid52 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 52∣2*n) : False := by
  have pp : Nat.Prime 389591181597081096683521 :=
    proth (k:=21626655) (m:=53) (a:=17) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 389591181597081096683521%3≠2) (e.symm ▸ zr)) xm
  have bad : 29∣component n 389591181597081096683521 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 29) (by decide) bad (by decide) (by decide)
theorem avoid63 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 63∣2*n) : False := by
  have pp : Nat.Prime 1328165573307087716353 :=
    proth (k:=9) (m:=66) (a:=5) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 1328165573307087716353%3≠2) (e.symm ▸ zr)) xm
  have bad : 73∣component n 1328165573307087716353 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 73) (by decide) bad (by decide) (by decide)
theorem avoid64 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 64∣2*n) : False := by
  have pp : Nat.Prime 2634732075339197803231444993 :=
    proth (k:=17853639) (m:=66) (a:=5) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 2634732075339197803231444993%3≠2) (e.symm ▸ zr)) xm
  have bad : 7∣component n 2634732075339197803231444993 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=7) (by decide) bad
theorem avoid66 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 66∣2*n) : False := by
  have pp : Nat.Prime 4457323664018586376077313 :=
    proth (k:=7551) (m:=68) (a:=5) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 4457323664018586376077313%3≠2) (e.symm ▸ zr)) xm
  have bad : 7∣component n 4457323664018586376077313 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=7) (by decide) bad
theorem avoid86 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 86∣2*n) : False := by
  have pp : Nat.Prime 6195449970597928748332522715641578258433 :=
    proth (k:=20018578522347) (m:=87) (a:=5) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 6195449970597928748332522715641578258433%3≠2) (e.symm ▸ zr)) xm
  have bad : 7∣component n 6195449970597928748332522715641578258433 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=7) (by decide) bad
theorem avoid90 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 90∣2*n) : False := by
  have pp : Nat.Prime 985016348367230226078056532654006730753 :=
    proth (k:=198922467387) (m:=91) (a:=5) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 985016348367230226078056532654006730753%3≠2) (e.symm ▸ zr)) xm
  have bad : 13∣component n 985016348367230226078056532654006730753 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 13) (by decide) bad (by decide) (by decide)
theorem avoid96 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 96∣2*n) : False := by
  have pp : Nat.Prime 8453027931784477309850388309101819121893377 :=
    proth (k:=3334131633063) (m:=100) (a:=5) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 8453027931784477309850388309101819121893377%3≠2) (e.symm ▸ zr)) xm
  have bad : 127∣component n 8453027931784477309850388309101819121893377 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 127) (by decide) bad (by decide) (by decide)
theorem avoid99 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 99∣2*n) : False := by
  have pp : Nat.Prime 329244355096077565991935730125897729 :=
    proth (k:=16233) (m:=103) (a:=11) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 329244355096077565991935730125897729%3≠2) (e.symm ▸ zr)) xm
  have bad : 5∣component n 329244355096077565991935730125897729 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=5) (by decide) bad
theorem avoid122 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 122∣2*n) : False := by
  have pp : Nat.Prime 111331351706159727817280425663664652445286401 :=
    proth (k:=5234775) (m:=123) (a:=19) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 111331351706159727817280425663664652445286401%3≠2) (e.symm ▸ zr)) xm
  have bad : 197∣component n 111331351706159727817280425663664652445286401 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 197) (by decide) bad (by decide) (by decide)
theorem avoid132 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 132∣2*n) : False := by
  have pp : Nat.Prime 46842071212744845599962218807393559947324348854918184961 :=
    proth (k:=1075441212722595) (m:=134) (a:=7) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 46842071212744845599962218807393559947324348854918184961%3≠2) (e.symm ▸ zr)) xm
  have bad : 7∣component n 46842071212744845599962218807393559947324348854918184961 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=7) (by decide) bad
theorem avoid142 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 142∣2*n) : False := by
  have pp : Nat.Prime 363618066009591119386121910507749518730588867002369 :=
    proth (k:=8152599) (m:=144) (a:=11) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 363618066009591119386121910507749518730588867002369%3≠2) (e.symm ▸ zr)) xm
  have bad : 5∣component n 363618066009591119386121910507749518730588867002369 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=5) (by decide) bad
theorem avoid146 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 146∣2*n) : False := by
  have pp : Nat.Prime 13235038053749721162769301995307025251972223086886913 :=
    proth (k:=37092477) (m:=147) (a:=5) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 13235038053749721162769301995307025251972223086886913%3≠2) (e.symm ▸ zr)) xm
  have bad : 73∣component n 13235038053749721162769301995307025251972223086886913 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 73) (by decide) bad (by decide) (by decide)
theorem avoid147 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 147∣2*n) : False := by
  have pp : Nat.Prime 88894220732640180500173831441107513117330143465963521 :=
    proth (k:=124567335) (m:=148) (a:=7) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 88894220732640180500173831441107513117330143465963521%3≠2) (e.symm ▸ zr)) xm
  have d1 : 5503∣component n 88894220732640180500173831441107513117330143465963521 := eq0 ▸ (by decide)
  have y1 := odd_enters m (by decide : Nat.Prime 5503) (by decide) (d1.trans (component_dvd m xm))
  have eq1 := successor m (by decide : Nat.Prime 5503) (by decide) (fun e => (by decide : 5503%4≠1) (e.symm ▸ wr)) (by omega) y1
  have bad : 43∣component n 5503 := eq1 ▸ (by decide)
  exact forbidden m y1 (by decide : Nat.Prime 43) (by decide) bad (by decide) (by decide)
theorem avoid150 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 150∣2*n) : False := by
  have pp : Nat.Prime 124204803210043452689216278205372864748572142206977 :=
    proth (k:=5439) (m:=153) (a:=5) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 124204803210043452689216278205372864748572142206977%3≠2) (e.symm ▸ zr)) xm
  have bad : 13∣component n 124204803210043452689216278205372864748572142206977 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 13) (by decide) bad (by decide) (by decide)
theorem avoid164 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 164∣2*n) : False := by
  have pp : Nat.Prime 343390041044181900054983258125842173093877961821829176754177 :=
    proth (k:=1835601567) (m:=166) (a:=5) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 343390041044181900054983258125842173093877961821829176754177%3≠2) (e.symm ▸ zr)) xm
  have bad : 17∣component n 343390041044181900054983258125842173093877961821829176754177 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 17) (by decide) bad (by decide) (by decide)
theorem avoid166 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 166∣2*n) : False := by
  have pp : Nat.Prime 8005705634611551271269985633916919970948098093294822472135213057 :=
    proth (k:=2674670937447) (m:=170) (a:=5) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 8005705634611551271269985633916919970948098093294822472135213057%3≠2) (e.symm ▸ zr)) xm
  have bad : 7∣component n 8005705634611551271269985633916919970948098093294822472135213057 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=7) (by decide) bad
theorem avoid195 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 195∣2*n) : False := by
  have pp : Nat.Prime 9761213910603494986281795830720869047027739722070601061612088452553113601 :=
    proth (k:=48595346636925) (m:=196) (a:=7) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 9761213910603494986281795830720869047027739722070601061612088452553113601%3≠2) (e.symm ▸ zr)) xm
  have bad : 17∣component n 9761213910603494986281795830720869047027739722070601061612088452553113601 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 17) (by decide) bad (by decide) (by decide)
theorem avoid201 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 201∣2*n) : False := by
  have pp : Nat.Prime 124569837190956926160012901398286924947521176078042100592562667521 :=
    proth (k:=4845) (m:=203) (a:=31) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 124569837190956926160012901398286924947521176078042100592562667521%3≠2) (e.symm ▸ zr)) xm
  have bad : 683∣component n 124569837190956926160012901398286924947521176078042100592562667521 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 683) (by decide) bad (by decide) (by decide)
theorem avoid205 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 205∣2*n) : False := by
  have pp : Nat.Prime 47905779865361936656012887182939964920375512098173614759150973091841 :=
    proth (k:=232905) (m:=206) (a:=17) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 47905779865361936656012887182939964920375512098173614759150973091841%3≠2) (e.symm ▸ zr)) xm
  have bad : 89∣component n 47905779865361936656012887182939964920375512098173614759150973091841 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 89) (by decide) bad (by decide) (by decide)
theorem avoid207 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 207∣2*n) : False := by
  have pp : Nat.Prime 2468256835981809063232453773836025757474103798450369795022913537 :=
    proth (k:=3) (m:=208) (a:=5) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 2468256835981809063232453773836025757474103798450369795022913537%3≠2) (e.symm ▸ zr)) xm
  have bad : 7∣component n 2468256835981809063232453773836025757474103798450369795022913537 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=7) (by decide) bad
theorem avoid226 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 226∣2*n) : False := by
  have pp : Nat.Prime 12940774400232307101440167241769422723345829322819474790929732919623681 :=
    proth (k:=15) (m:=228) (a:=7) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 12940774400232307101440167241769422723345829322819474790929732919623681%3≠2) (e.symm ▸ zr)) xm
  have bad : 23∣component n 12940774400232307101440167241769422723345829322819474790929732919623681 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 23) (by decide) bad (by decide) (by decide)
theorem avoid251 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 251∣2*n) : False := by
  have pp : Nat.Prime 4661686559697520141696768482149753369468062525063355663959099333948327408328477720621088769 :=
    proth (k:=322072887044529) (m:=252) (a:=11) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 4661686559697520141696768482149753369468062525063355663959099333948327408328477720621088769%3≠2) (e.symm ▸ zr)) xm
  have bad : 5∣component n 4661686559697520141696768482149753369468062525063355663959099333948327408328477720621088769 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=5) (by decide) bad
theorem avoid256 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 256∣2*n) : False := by
  have pp : Nat.Prime 17130909274892224204742287276924036176273326254751752815854448838235991288094780293121 :=
    proth (k:=36986355) (m:=257) (a:=13) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 17130909274892224204742287276924036176273326254751752815854448838235991288094780293121%3≠2) (e.symm ▸ zr)) xm
  have bad : 151∣component n 17130909274892224204742287276924036176273326254751752815854448838235991288094780293121 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 151) (by decide) bad (by decide) (by decide)
theorem avoid268 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 268∣2*n) : False := by
  have pp : Nat.Prime 2549752921046269405581793752705868564968158976255933121643003787782311874331836153857 :=
    proth (k:=21) (m:=275) (a:=5) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 2549752921046269405581793752705868564968158976255933121643003787782311874331836153857%3≠2) (e.symm ▸ zr)) xm
  have bad : 61∣component n 2549752921046269405581793752705868564968158976255933121643003787782311874331836153857 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 61) (by decide) bad (by decide) (by decide)
theorem avoid274 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 274∣2*n) : False := by
  have pp : Nat.Prime 14115943365514250354145507721473048310634465196002943340227966648657758190783005999517879087661057 :=
    proth (k:=58130105122923) (m:=276) (a:=5) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 14115943365514250354145507721473048310634465196002943340227966648657758190783005999517879087661057%3≠2) (e.symm ▸ zr)) xm
  have bad : 359∣component n 14115943365514250354145507721473048310634465196002943340227966648657758190783005999517879087661057 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 359) (by decide) bad (by decide) (by decide)
theorem avoid275 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 275∣2*n) : False := by
  have pp : Nat.Prime 21706410867284183773918607615892588503368932816149080940707125960217647030740397154369537 :=
    proth (k:=22347) (m:=278) (a:=5) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 21706410867284183773918607615892588503368932816149080940707125960217647030740397154369537%3≠2) (e.symm ▸ zr)) xm
  have bad : 1237∣component n 21706410867284183773918607615892588503368932816149080940707125960217647030740397154369537 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 1237) (by decide) bad (by decide) (by decide)
theorem avoid286 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 286∣2*n) : False := by
  have pp : Nat.Prime 39026241630054464719628466792715223313011205973266318488398292576561696100149763734405467204485121 :=
    proth (k:=78472588395) (m:=287) (a:=7) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 39026241630054464719628466792715223313011205973266318488398292576561696100149763734405467204485121%3≠2) (e.symm ▸ zr)) xm
  have bad : 7∣component n 39026241630054464719628466792715223313011205973266318488398292576561696100149763734405467204485121 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=7) (by decide) bad
theorem avoid287 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 287∣2*n) : False := by
  have pp : Nat.Prime 8616199811120607420936651525911599484843427835956562101915628787855967541641994840097018793676505089 :=
    proth (k:=8662575142599) (m:=288) (a:=17) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 8616199811120607420936651525911599484843427835956562101915628787855967541641994840097018793676505089%3≠2) (e.symm ▸ zr)) xm
  have bad : 5∣component n 8616199811120607420936651525911599484843427835956562101915628787855967541641994840097018793676505089 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=5) (by decide) bad
theorem avoid299 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 299∣2*n) : False := by
  have pp : Nat.Prime 8877983111156101952496236720535971321424093625903297524052496806812273195606595823109462257846294937601 :=
    proth (k:=272392805475) (m:=303) (a:=11) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 8877983111156101952496236720535971321424093625903297524052496806812273195606595823109462257846294937601%3≠2) (e.symm ▸ zr)) xm
  have bad : 139∣component n 8877983111156101952496236720535971321424093625903297524052496806812273195606595823109462257846294937601 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 139) (by decide) bad (by decide) (by decide)
theorem avoid334 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 334∣2*n) : False := by
  have pp : Nat.Prime 123674225173573992898560847848428356149321021066302878018107598177018659542826127082041293423471601718919169 :=
    proth (k:=27609) (m:=340) (a:=7) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 123674225173573992898560847848428356149321021066302878018107598177018659542826127082041293423471601718919169%3≠2) (e.symm ▸ zr)) xm
  have bad : 5∣component n 123674225173573992898560847848428356149321021066302878018107598177018659542826127082041293423471601718919169 := eq0 ▸ (by decide)
  exact saturated m (by decide) xm (q:=5) (by decide) bad
theorem avoid375 {n w z : ℕ} (m : Model n w z) (zb : 2^50≤z)
    (zr : z%3=2) (wr : w%4=1) (fd : Nat.fermatNumber 375∣2*n) : False := by
  have pp : Nat.Prime 225715315980566002163147019003675038798347842967250462771248078804348279177125790453360329262973588113571099847816118273 :=
    proth (k:=733251) (m:=376) (a:=5) (by decide) (by decide) (by decide) (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have xm := seed_mem m pp (by decide) fd (by rw [←TwoCorePrimeTable.power_eq]; decide +kernel)
  have wlo := m.wlo
  have whi := m.whi
  have eq0 := successor m pp (by decide) (by omega) (fun e => (by decide : 225715315980566002163147019003675038798347842967250462771248078804348279177125790453360329262973588113571099847816118273%3≠2) (e.symm ▸ zr)) xm
  have bad : 401∣component n 225715315980566002163147019003675038798347842967250462771248078804348279177125790453360329262973588113571099847816118273 := eq0 ▸ (by decide)
  exact forbidden m xm (by decide : Nat.Prime 401) (by decide) bad (by decide) (by decide)
end CrossIndices
