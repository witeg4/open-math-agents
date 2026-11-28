import FermatChains
import PrimeFactorial

/-! Successor obstructions for thirty-two high Fermat layers.
Seed factors are from the FermatSearch discovery list. All numerical facts
used below are verified in the Lean kernel. -/
namespace FermatLayers
open FermatChains
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000


private theorem prime5 : Nat.Prime 5 := by decide

private theorem prime7 : Nat.Prime 7 := by decide

private theorem prime11 : Nat.Prime 11 := by decide

private theorem prime13 : Nat.Prime 13 := by decide

private theorem prime19 : Nat.Prime 19 := by decide

private theorem prime23 : Nat.Prime 23 := by decide

private theorem prime29 : Nat.Prime 29 := by decide

private theorem prime37 : Nat.Prime 37 := by decide

private theorem prime97 : Nat.Prime 97 := by decide

private theorem prime103 : Nat.Prime 103 := by decide

private theorem prime139 : Nat.Prime 139 := by decide

private theorem prime227 : Nat.Prime 227 := by decide

private theorem prime263 : Nat.Prime 263 := by decide

private theorem prime389 : Nat.Prime 389 := by decide

private theorem prime419 : Nat.Prime 419 := by decide

private theorem prime683 : Nat.Prime 683 := by decide

private theorem prime727 : Nat.Prime 727 := by decide

private theorem prime1109 : Nat.Prime 1109 := PrimeFactorial.sound (by decide +kernel)

private theorem prime1667 : Nat.Prime 1667 := PrimeFactorial.sound (by decide +kernel)

private theorem prime1847 : Nat.Prime 1847 := PrimeFactorial.sound (by decide +kernel)

private theorem prime1871 : Nat.Prime 1871 := PrimeFactorial.sound (by decide +kernel)

private theorem prime1949 : Nat.Prime 1949 := PrimeFactorial.sound (by decide +kernel)

private theorem prime2029 : Nat.Prime 2029 := PrimeFactorial.sound (by decide +kernel)

private theorem prime4057 : Nat.Prime 4057 := PrimeFactorial.sound (by decide +kernel)

private theorem prime5011 : Nat.Prime 5011 := PrimeFactorial.sound (by decide +kernel)

private theorem prime6703 : Nat.Prime 6703 := PrimeFactorial.sound (by decide +kernel)

private theorem prime7541 : Nat.Prime 7541 := PrimeFactorial.sound (by decide +kernel)

private theorem prime10243 : Nat.Prime 10243 := PrimeFactorial.sound (by decide +kernel)

private theorem prime10487 : Nat.Prime 10487 := PrimeFactorial.sound (by decide +kernel)

private theorem prime11299 : Nat.Prime 11299 := PrimeFactorial.sound (by decide +kernel)

private theorem prime17839 : Nat.Prime 17839 := PrimeFactorial.sound (by decide +kernel)

private theorem prime18149 : Nat.Prime 18149 := PrimeFactorial.sound (by decide +kernel)

private theorem prime19489 : Nat.Prime 19489 := PrimeFactorial.sound (by decide +kernel)

private theorem prime23339 : Nat.Prime 23339 := PrimeFactorial.sound (by decide +kernel)

private theorem prime35677 : Nat.Prime 35677 := PrimeFactorial.sound (by decide +kernel)

private theorem prime40087 : Nat.Prime 40087 := PrimeFactorial.sound (by decide +kernel)

private theorem prime48049 : Nat.Prime 48049 := PrimeFactorial.sound (by decide +kernel)

private theorem prime68749 : Nat.Prime 68749 := PrimeFactorial.sound (by decide +kernel)

private theorem prime81281 : Nat.Prime 81281 := PrimeFactorial.sound (by decide +kernel)

private theorem prime89009 : Nat.Prime 89009 := PrimeFactorial.sound (by decide +kernel)

private theorem prime96097 : Nat.Prime 96097 := PrimeFactorial.sound (by decide +kernel)

private theorem prime97859 : Nat.Prime 97859 := PrimeFactorial.sound (by decide +kernel)

private theorem prime3972019 : Nat.Prime 3972019 := PrimeFactorial.sound (by decide +kernel)

private theorem prime27962027 : Nat.Prime 27962027 := by norm_num

private theorem layer21 (g : Graph 21) : False := by
  have n4485296422913 := g.start 4485296422913 (by decide) (by decide +kernel) (by decide +kernel)
  have n81281 := g.child n4485296422913 prime81281 (by decide) (by decide +kernel)
  have n10487 := g.child n4485296422913 prime10487 (by decide) (by decide +kernel)
  exact g.collision n81281 n10487 (by decide) prime19 (by decide) (by decide +kernel) (by decide +kernel)

private theorem layer23 (g : Graph 23) : False := by
  have n167772161 := g.start 167772161 (by decide) (by decide +kernel) (by decide +kernel)
  have n27962027 := g.child n167772161 prime27962027 (by decide) (by decide +kernel)
  have n7541 := g.child n27962027 prime7541 (by decide) (by decide +kernel)
  have n419 := g.child n7541 prime419 (by decide) (by decide +kernel)
  have n103 := g.child n27962027 prime103 (by decide) (by decide +kernel)
  have n13 := g.child n103 prime13 (by decide) (by decide +kernel)
  exact g.collision n419 n13 (by decide) prime7 (by decide) (by decide +kernel) (by decide +kernel)

private theorem layer30 (g : Graph 30) : False := by
  have n640126220763137 := g.start 640126220763137 (by decide) (by decide +kernel) (by decide +kernel)
  have n37 := g.child n640126220763137 prime37 (by decide) (by decide +kernel)
  have n19 := g.child n37 prime19 (by decide) (by decide +kernel)
  have n3972019 := g.child n640126220763137 prime3972019 (by decide) (by decide +kernel)
  exact g.collision n19 n3972019 (by decide) prime5 (by decide) (by decide +kernel) (by decide +kernel)

private theorem layer36 (g : Graph 36) : False := by
  have n2748779069441 := g.start 2748779069441 (by decide) (by decide +kernel) (by decide +kernel)
  have n1847 := g.child n2748779069441 prime1847 (by decide) (by decide +kernel)
  exact g.collision n1847 n2748779069441 (by decide) prime7 (by decide) (by decide +kernel) (by decide +kernel)

private theorem layer37 (g : Graph 37) : False := by
  have n701179711390136401921 := g.start 701179711390136401921 (by decide) (by decide +kernel) (by decide +kernel)
  have n96097 := g.child n701179711390136401921 prime96097 (by decide) (by decide +kernel)
  have n48049 := g.child n96097 prime48049 (by decide) (by decide +kernel)
  exact g.square n48049 prime5 (by decide) (by decide +kernel)

private theorem layer38 (g : Graph 38) : False := by
  have n6597069766657 := g.start 6597069766657 (by decide) (by decide +kernel) (by decide +kernel)
  have n10243 := g.child n6597069766657 prime10243 (by decide) (by decide +kernel)
  have n13 := g.child n10243 prime13 (by decide) (by decide +kernel)
  exact g.collision n13 n6597069766657 (by decide) prime7 (by decide) (by decide +kernel) (by decide +kernel)

private theorem layer39 (g : Graph 39) : False := by
  have n46179488366593 := g.start 46179488366593 (by decide) (by decide +kernel) (by decide +kernel)
  have n263 := g.child n46179488366593 prime263 (by decide) (by decide +kernel)
  exact g.collision n263 n46179488366593 (by decide) prime11 (by decide) (by decide +kernel) (by decide +kernel)

private theorem layer43 (g : Graph 43) : False := by
  have n7482850493766970889994241 := g.start 7482850493766970889994241 (by decide) (by decide +kernel) (by decide +kernel)
  have n23339 := g.child n7482850493766970889994241 prime23339 (by decide) (by decide +kernel)
  have n389 := g.child n23339 prime389 (by decide) (by decide +kernel)
  exact g.collision n389 n23339 (by decide) prime5 (by decide) (by decide +kernel) (by decide +kernel)

private theorem layer52 (g : Graph 52) : False := by
  have n1475547810493913550438096961537 := g.start 1475547810493913550438096961537 (by decide) (by decide +kernel) (by decide +kernel)
  exact g.square n1475547810493913550438096961537 prime7 (by decide) (by decide +kernel)

private theorem layer55 (g : Graph 55) : False := by
  have n4179340454199820289 := g.start 4179340454199820289 (by decide) (by decide +kernel) (by decide +kernel)
  have n11299 := g.child n4179340454199820289 prime11299 (by decide) (by decide +kernel)
  exact g.square n11299 prime5 (by decide) (by decide +kernel)

private theorem layer58 (g : Graph 58) : False := by
  have n219055085875300925441 := g.start 219055085875300925441 (by decide) (by decide +kernel) (by decide +kernel)
  have n1667 := g.child n219055085875300925441 prime1667 (by decide) (by decide +kernel)
  exact g.collision n1667 n219055085875300925441 (by decide) prime139 (by decide) (by decide +kernel) (by decide +kernel)

private theorem layer61 (g : Graph 61) : False := by
  have n4057181540151185357230047233 := g.start 4057181540151185357230047233 (by decide) (by decide +kernel) (by decide +kernel)
  have n97 := g.child n4057181540151185357230047233 prime97 (by decide) (by decide +kernel)
  exact g.square n97 prime7 (by decide) (by decide +kernel)

private theorem layer65 (g : Graph 65) : False := by
  have n357393347081793620781479724788482049 := g.start 357393347081793620781479724788482049 (by decide) (by decide +kernel) (by decide +kernel)
  exact g.square n357393347081793620781479724788482049 prime5 (by decide) (by decide +kernel)

private theorem layer73 (g : Graph 73) : False := by
  have n188894659314785808547841 := g.start 188894659314785808547841 (by decide) (by decide +kernel) (by decide +kernel)
  exact g.square n188894659314785808547841 prime7 (by decide) (by decide +kernel)

private theorem layer77 (g : Graph 77) : False := by
  have n256896736668108699625062401 := g.start 256896736668108699625062401 (by decide) (by decide +kernel) (by decide +kernel)
  exact g.square n256896736668108699625062401 prime11 (by decide) (by decide +kernel)

private theorem layer81 (g : Graph 81) : False := by
  have n5241902353849032101525979137 := g.start 5241902353849032101525979137 (by decide) (by decide +kernel) (by decide +kernel)
  have n13 := g.child n5241902353849032101525979137 prime13 (by decide) (by decide +kernel)
  exact g.collision n13 n5241902353849032101525979137 (by decide) prime7 (by decide) (by decide +kernel) (by decide +kernel)

private theorem layer86 (g : Graph 86) : False := by
  have n6195449970597928748332522715641578258433 := g.start 6195449970597928748332522715641578258433 (by decide) (by decide +kernel) (by decide +kernel)
  have n89009 := g.child n6195449970597928748332522715641578258433 prime89009 (by decide) (by decide +kernel)
  have n1109 := g.child n6195449970597928748332522715641578258433 prime1109 (by decide) (by decide +kernel)
  exact g.collision n89009 n1109 (by decide) prime5 (by decide) (by decide +kernel) (by decide +kernel)

private theorem layer88 (g : Graph 88) : False := by
  have n148481934042154969241780501829489000449 := g.start 148481934042154969241780501829489000449 (by decide) (by decide +kernel) (by decide +kernel)
  exact g.square n148481934042154969241780501829489000449 prime5 (by decide) (by decide +kernel)

private theorem layer90 (g : Graph 90) : False := by
  have n985016348367230226078056532654006730753 := g.start 985016348367230226078056532654006730753 (by decide) (by decide +kernel) (by decide +kernel)
  exact g.square n985016348367230226078056532654006730753 prime23 (by decide) (by decide +kernel)

private theorem layer99 (g : Graph 99) : False := by
  have n329244355096077565991935730125897729 := g.start 329244355096077565991935730125897729 (by decide) (by decide +kernel) (by decide +kernel)
  have n227 := g.child n329244355096077565991935730125897729 prime227 (by decide) (by decide +kernel)
  have n19 := g.child n227 prime19 (by decide) (by decide +kernel)
  exact g.collision n19 n329244355096077565991935730125897729 (by decide) prime5 (by decide) (by decide +kernel) (by decide +kernel)

private theorem layer103 (g : Graph 103) : False := by
  have n308096120572890968848095925369777111595921440769 := g.start 308096120572890968848095925369777111595921440769 (by decide) (by decide +kernel) (by decide +kernel)
  have n13 := g.child n308096120572890968848095925369777111595921440769 prime13 (by decide) (by decide +kernel)
  exact g.collision n13 n308096120572890968848095925369777111595921440769 (by decide) prime7 (by decide) (by decide +kernel) (by decide +kernel)

private theorem layer107 (g : Graph 107) : False := by
  have n3346902437331832346018436558958369334886401 := g.start 3346902437331832346018436558958369334886401 (by decide) (by decide +kernel) (by decide +kernel)
  have n6703 := g.child n3346902437331832346018436558958369334886401 prime6703 (by decide) (by decide +kernel)
  have n419 := g.child n6703 prime419 (by decide) (by decide +kernel)
  exact g.collision n419 n3346902437331832346018436558958369334886401 (by decide) prime7 (by decide) (by decide +kernel) (by decide +kernel)

private theorem layer116 (g : Graph 116) : False := by
  have n4563438810603420826872624280490561141381005313 := g.start 4563438810603420826872624280490561141381005313 (by decide) (by decide +kernel) (by decide +kernel)
  exact g.square n4563438810603420826872624280490561141381005313 prime29 (by decide) (by decide +kernel)

private theorem layer132 (g : Graph 132) : False := by
  have n46842071212744845599962218807393559947324348854918184961 := g.start 46842071212744845599962218807393559947324348854918184961 (by decide) (by decide +kernel) (by decide +kernel)
  have n727 := g.child n46842071212744845599962218807393559947324348854918184961 prime727 (by decide) (by decide +kernel)
  exact g.collision n727 n46842071212744845599962218807393559947324348854918184961 (by decide) prime7 (by decide) (by decide +kernel) (by decide +kernel)

private theorem layer133 (g : Graph 133) : False := by
  have n3836232386548105510567872577199319351015739156856833 := g.start 3836232386548105510567872577199319351015739156856833 (by decide) (by decide +kernel) (by decide +kernel)
  have n4057 := g.child n3836232386548105510567872577199319351015739156856833 prime4057 (by decide) (by decide +kernel)
  have n2029 := g.child n4057 prime2029 (by decide) (by decide +kernel)
  have n29 := g.child n2029 prime29 (by decide) (by decide +kernel)
  exact g.collision n29 n2029 (by decide) prime5 (by decide) (by decide +kernel) (by decide +kernel)

private theorem layer147 (g : Graph 147) : False := by
  have n2230074519853062314153571827264836150598041600001 := g.start 2230074519853062314153571827264836150598041600001 (by decide) (by decide +kernel) (by decide +kernel)
  have n18149 := g.child n2230074519853062314153571827264836150598041600001 prime18149 (by decide) (by decide +kernel)
  exact g.square n18149 prime5 (by decide) (by decide +kernel)

private theorem layer150 (g : Graph 150) : False := by
  have n287733134849521512021350451441018219494761719398401 := g.start 287733134849521512021350451441018219494761719398401 (by decide) (by decide +kernel) (by decide +kernel)
  have n68749 := g.child n287733134849521512021350451441018219494761719398401 prime68749 (by decide) (by decide +kernel)
  exact g.square n68749 prime5 (by decide) (by decide +kernel)

private theorem layer164 (g : Graph 164) : False := by
  have n343390041044181900054983258125842173093877961821829176754177 := g.start 343390041044181900054983258125842173093877961821829176754177 (by decide) (by decide +kernel) (by decide +kernel)
  have n19489 := g.child n343390041044181900054983258125842173093877961821829176754177 prime19489 (by decide) (by decide +kernel)
  have n1949 := g.child n19489 prime1949 (by decide) (by decide +kernel)
  exact g.square n1949 prime5 (by decide) (by decide +kernel)

private theorem layer166 (g : Graph 166) : False := by
  have n8005705634611551271269985633916919970948098093294822472135213057 := g.start 8005705634611551271269985633916919970948098093294822472135213057 (by decide) (by decide +kernel) (by decide +kernel)
  have n40087 := g.child n8005705634611551271269985633916919970948098093294822472135213057 prime40087 (by decide) (by decide +kernel)
  have n5011 := g.child n40087 prime5011 (by decide) (by decide +kernel)
  exact g.collision n5011 n8005705634611551271269985633916919970948098093294822472135213057 (by decide) prime7 (by decide) (by decide +kernel) (by decide +kernel)

private theorem layer184 (g : Graph 184) : False := by
  have n22953190542224652377639611826608942557783370967811443134226759681 := g.start 22953190542224652377639611826608942557783370967811443134226759681 (by decide) (by decide +kernel) (by decide +kernel)
  exact g.square n22953190542224652377639611826608942557783370967811443134226759681 prime11 (by decide) (by decide +kernel)

private theorem layer201 (g : Graph 201) : False := by
  have n124569837190956926160012901398286924947521176078042100592562667521 := g.start 124569837190956926160012901398286924947521176078042100592562667521 (by decide) (by decide +kernel) (by decide +kernel)
  have n35677 := g.child n124569837190956926160012901398286924947521176078042100592562667521 prime35677 (by decide) (by decide +kernel)
  have n17839 := g.child n35677 prime17839 (by decide) (by decide +kernel)
  have n683 := g.child n124569837190956926160012901398286924947521176078042100592562667521 prime683 (by decide) (by decide +kernel)
  have n19 := g.child n683 prime19 (by decide) (by decide +kernel)
  exact g.collision n17839 n19 (by decide) prime5 (by decide) (by decide +kernel) (by decide +kernel)

private theorem layer232 (g : Graph 232) : False := by
  have n7829316209512367114436352285045953475968909194037786694784768894390715704934401 := g.start 7829316209512367114436352285045953475968909194037786694784768894390715704934401 (by decide) (by decide +kernel) (by decide +kernel)
  have n1871 := g.child n7829316209512367114436352285045953475968909194037786694784768894390715704934401 prime1871 (by decide) (by decide +kernel)
  have n13 := g.child n1871 prime13 (by decide) (by decide +kernel)
  have n97859 := g.child n7829316209512367114436352285045953475968909194037786694784768894390715704934401 prime97859 (by decide) (by decide +kernel)
  exact g.collision n13 n97859 (by decide) prime7 (by decide) (by decide +kernel) (by decide +kernel)

private structure CheckedLayer where
  index : ℕ
  impossible : Graph index → False

private def checked : List CheckedLayer := [
  ⟨21, layer21⟩, ⟨23, layer23⟩, ⟨30, layer30⟩, ⟨36, layer36⟩,
  ⟨37, layer37⟩, ⟨38, layer38⟩, ⟨39, layer39⟩, ⟨43, layer43⟩,
  ⟨52, layer52⟩, ⟨55, layer55⟩, ⟨58, layer58⟩, ⟨61, layer61⟩,
  ⟨65, layer65⟩, ⟨73, layer73⟩, ⟨77, layer77⟩, ⟨81, layer81⟩,
  ⟨86, layer86⟩, ⟨88, layer88⟩, ⟨90, layer90⟩, ⟨99, layer99⟩,
  ⟨103, layer103⟩, ⟨107, layer107⟩, ⟨116, layer116⟩, ⟨132, layer132⟩,
  ⟨133, layer133⟩, ⟨147, layer147⟩, ⟨150, layer150⟩, ⟨164, layer164⟩,
  ⟨166, layer166⟩, ⟨184, layer184⟩, ⟨201, layer201⟩, ⟨232, layer232⟩
]

def layers : List ℕ := checked.map CheckedLayer.index

theorem layer_count : layers.length=32 ∧ layers.Nodup := by decide +kernel

theorem excluded {n t : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) (member : t∈layers) :
    padicValNat 2 n%2^(t+1)≠2^t := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp member
  intro eq
  obtain ⟨G⟩ := FermatChains.make perfect only eq
  exact row.impossible G

#print axioms layer_count
#print axioms excluded
theorem valuation_shape {m t : ℕ} (pos : m≠0) (valuation : padicValNat 2 m=t) :
    m%2^(t+1)=2^t := by
  have v : m.factorization 2=t := (Nat.factorization_def m Nat.prime_two).trans valuation
  have divides : 2^t∣m := (Nat.prime_two.pow_dvd_iff_le_factorization pos).mpr (by omega)
  obtain ⟨k,eq⟩ := divides
  have odd : Odd k := by
    by_contra h
    obtain ⟨u,ku⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)
    have too : 2^(t+1)∣m := ⟨u,by rw [eq,ku,pow_succ]; ring⟩
    have high := (Nat.prime_two.pow_dvd_iff_le_factorization pos).mp too
    omega
  obtain ⟨u,ku⟩ := odd
  have decomp : m=2^t+2^(t+1)*u := by rw [eq,ku,pow_succ]; ring
  have lt : 2^t<2^(t+1) := by rw [pow_succ]; have := Nat.two_pow_pos t; omega
  rw [decomp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]

theorem excluded_valuation {n t : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3)
    (pos : padicValNat 2 n≠0) (member : t∈layers) :
    padicValNat 2 (padicValNat 2 n)≠t := by
  exact fun eq => excluded perfect only member (valuation_shape pos eq)

#print axioms excluded_valuation

end FermatLayers
