import OMAStatements.S_mo_266492

/-!
# A finite 3-Engel group violating every signed pentagon identity

In the binary algebra of substrings of xyzw and yzwx, both length-four words
represent the same central coordinate. In a triple Engel commutator their
contributions cancel. On the four letter generators, three of the five pentagon
factors contribute the nonzero central element. All five are self-inverse.
-/

namespace OMA.S_mo_266492

/-- Substituting (a,b,b,b) leaves a single signed 3-Engel commutator. -/
theorem engel_of_pentagon {G : Type*} [Group G] (s : Fin 5 → Bool)
    (h : ∀ x y z w : G, pentagon s x y z w = 1) : engelThree G := by
  intro a b
  have self (c : G) : bracket c c = 1 := by simp [bracket, mul_assoc]
  have one_left (c : G) : bracket 1 c = 1 := by simp [bracket]
  have one_right (c : G) : bracket c 1 = 1 := by simp [bracket]
  have sign_one (v : Bool) : signed v (1 : G) = 1 := by cases v <;> simp [signed]
  have hs := h a b b b
  simp only [pentagon,self,one_left,one_right,sign_one,mul_one] at hs
  cases h0 : s 0 <;> simpa [signed,h0] using hs

namespace WordGroup

/-- Coordinates of 1+A. Concatenation multiplies substrings of xyzw and yzwx.
Both complete words give the same top coordinate; all longer words vanish. -/
structure U where
  cx : ZMod 2
  cy : ZMod 2
  cz : ZMod 2
  cw : ZMod 2
  cxy : ZMod 2
  cyz : ZMod 2
  czw : ZMod 2
  cwx : ZMod 2
  cxyz : ZMod 2
  cyzw : ZMod 2
  czwx : ZMod 2
  ctop : ZMod 2
  deriving DecidableEq

private theorem ext_coords {a b : U}
    (hx : a.cx = b.cx) (hy : a.cy = b.cy) (hz : a.cz = b.cz) (hw : a.cw = b.cw) (hxy : a.cxy = b.cxy) (hyz : a.cyz = b.cyz) (hzw : a.czw = b.czw) (hwx : a.cwx = b.cwx) (hxyz : a.cxyz = b.cxyz) (hyzw : a.cyzw = b.cyzw) (hzwx : a.czwx = b.czwx) (htop : a.ctop = b.ctop) : a = b := by
  cases a; cases b; simp_all

private def ident : U := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def prod (a b : U) : U where
  cx := a.cx + b.cx
  cy := a.cy + b.cy
  cz := a.cz + b.cz
  cw := a.cw + b.cw
  cxy := a.cxy + b.cxy + a.cx*b.cy
  cyz := a.cyz + b.cyz + a.cy*b.cz
  czw := a.czw + b.czw + a.cz*b.cw
  cwx := a.cwx + b.cwx + a.cw*b.cx
  cxyz := a.cxyz + b.cxyz + a.cx*b.cyz + a.cxy*b.cz
  cyzw := a.cyzw + b.cyzw + a.cy*b.czw + a.cyz*b.cw
  czwx := a.czwx + b.czwx + a.cz*b.cwx + a.czw*b.cx
  ctop := a.ctop + b.ctop + a.cx*b.cyzw + a.cxy*b.czw + a.cxyz*b.cw + a.cy*b.czwx + a.cyz*b.cwx + a.cyzw*b.cx

private def inv (a : U) : U :=
  let ix := -a.cx
  let iy := -a.cy
  let iz := -a.cz
  let iw := -a.cw
  let ixy := -a.cxy - ix*a.cy
  let iyz := -a.cyz - iy*a.cz
  let izw := -a.czw - iz*a.cw
  let iwx := -a.cwx - iw*a.cx
  let ixyz := -a.cxyz - ix*a.cyz - ixy*a.cz
  let iyzw := -a.cyzw - iy*a.czw - iyz*a.cw
  let izwx := -a.czwx - iz*a.cwx - izw*a.cx
  let itop := -a.ctop - ix*a.cyzw - ixy*a.czw - ixyz*a.cw - iy*a.czwx - iyz*a.cwx - iyzw*a.cx
  ⟨ix, iy, iz, iw, ixy, iyz, izw, iwx, ixyz, iyzw, izwx, itop⟩

instance : Group U where
  one := ident
  mul := prod
  inv := inv
  mul_assoc a b c := by change prod (prod a b) c = prod a (prod b c); apply ext_coords <;> dsimp only [prod] <;> ring
  one_mul a := by change prod ident a = a; apply ext_coords <;> simp [prod,ident]
  mul_one a := by change prod a ident = a; apply ext_coords <;> simp [prod,ident]
  inv_mul_cancel a := by change prod (inv a) a = ident; apply ext_coords <;> dsimp only [prod,inv,ident] <;> ring

/-- Solving (b*a)*c = a*b successively in the coordinate lengths. -/
private def difference (a b : U) : U :=
  let dx : ZMod 2 := 0
  let dy : ZMod 2 := 0
  let dz : ZMod 2 := 0
  let dw : ZMod 2 := 0
  let dxy : ZMod 2 := (a.cx*b.cy - b.cx*a.cy - (prod b a).cx*dy)
  let dyz : ZMod 2 := (a.cy*b.cz - b.cy*a.cz - (prod b a).cy*dz)
  let dzw : ZMod 2 := (a.cz*b.cw - b.cz*a.cw - (prod b a).cz*dw)
  let dwx : ZMod 2 := (a.cw*b.cx - b.cw*a.cx - (prod b a).cw*dx)
  let dxyz : ZMod 2 := (a.cx*b.cyz - b.cx*a.cyz - (prod b a).cx*dyz) + (a.cxy*b.cz - b.cxy*a.cz - (prod b a).cxy*dz)
  let dyzw : ZMod 2 := (a.cy*b.czw - b.cy*a.czw - (prod b a).cy*dzw) + (a.cyz*b.cw - b.cyz*a.cw - (prod b a).cyz*dw)
  let dzwx : ZMod 2 := (a.cz*b.cwx - b.cz*a.cwx - (prod b a).cz*dwx) + (a.czw*b.cx - b.czw*a.cx - (prod b a).czw*dx)
  let dtop : ZMod 2 := (a.cx*b.cyzw - b.cx*a.cyzw - (prod b a).cx*dyzw) + (a.cxy*b.czw - b.cxy*a.czw - (prod b a).cxy*dzw) + (a.cxyz*b.cw - b.cxyz*a.cw - (prod b a).cxyz*dw) + (a.cy*b.czwx - b.cy*a.czwx - (prod b a).cy*dzwx) + (a.cyz*b.cwx - b.cyz*a.cwx - (prod b a).cyz*dwx) + (a.cyzw*b.cx - b.cyzw*a.cx - (prod b a).cyzw*dx)
  ⟨dx, dy, dz, dw, dxy, dyz, dzw, dwx, dxyz, dyzw, dzwx, dtop⟩

private theorem bracket_eq (a b : U) : bracket a b = difference a b := by
  apply mul_left_cancel (a := b*a)
  have h : b * a * bracket a b = a * b := by unfold bracket; group
  rw [h]
  change prod a b = prod (prod b a) (difference a b)
  apply ext_coords <;> dsimp only [difference,prod] <;> ring

theorem engel : engelThree U := by
  intro a b
  simp only [bracket_eq]
  change difference (difference (difference a b) b) b = ident
  apply ext_coords <;> simp [difference,prod,ident] <;> ring_nf
  all_goals simp [show (2 : ZMod 2) = 0 by decide]

private def topOnly (v : ZMod 2) : U := ⟨0,0,0,0,0,0,0,0,0,0,0,v⟩

private lemma signed_top (q : Bool) (v : ZMod 2) : signed q (topOnly v) = topOnly v := by
  cases q
  · rfl
  · change inv (topOnly v) = topOnly v
    apply ext_coords <;> simp [topOnly,inv]

private lemma top_mul (v u : ZMod 2) : topOnly v * topOnly u = topOnly (v+u) := by
  change prod (topOnly v) (topOnly u) = _
  apply ext_coords <;> simp [prod,topOnly]

/-- Leibniz expansion on the first-degree projections. Signs disappear in characteristic two. -/
private def determinant (a b c d : U) : ZMod 2 :=
  a.cx*b.cy*c.cz*d.cw +
  a.cx*b.cy*c.cw*d.cz +
  a.cx*b.cz*c.cy*d.cw +
  a.cx*b.cz*c.cw*d.cy +
  a.cx*b.cw*c.cy*d.cz +
  a.cx*b.cw*c.cz*d.cy +
  a.cy*b.cx*c.cz*d.cw +
  a.cy*b.cx*c.cw*d.cz +
  a.cy*b.cz*c.cx*d.cw +
  a.cy*b.cz*c.cw*d.cx +
  a.cy*b.cw*c.cx*d.cz +
  a.cy*b.cw*c.cz*d.cx +
  a.cz*b.cx*c.cy*d.cw +
  a.cz*b.cx*c.cw*d.cy +
  a.cz*b.cy*c.cx*d.cw +
  a.cz*b.cy*c.cw*d.cx +
  a.cz*b.cw*c.cx*d.cy +
  a.cz*b.cw*c.cy*d.cx +
  a.cw*b.cx*c.cy*d.cz +
  a.cw*b.cx*c.cz*d.cy +
  a.cw*b.cy*c.cx*d.cz +
  a.cw*b.cy*c.cz*d.cx +
  a.cw*b.cz*c.cx*d.cy +
  a.cw*b.cz*c.cy*d.cx

set_option maxHeartbeats 2000000 in
theorem pentagon_value (s : Fin 5 → Bool) (a b c d : U) :
    pentagon s a b c d = topOnly (determinant a b c d) := by
  have h0 : bracket (bracket (bracket a b) c) d = topOnly (bracket (bracket (bracket a b) c) d).ctop := by
    apply ext_coords <;> simp [bracket_eq,difference,prod,topOnly]
  have h1 : bracket (bracket a (bracket b c)) d = topOnly (bracket (bracket a (bracket b c)) d).ctop := by
    apply ext_coords <;> simp [bracket_eq,difference,prod,topOnly]
  have h2 : bracket a (bracket (bracket b c) d) = topOnly (bracket a (bracket (bracket b c) d)).ctop := by
    apply ext_coords <;> simp [bracket_eq,difference,prod,topOnly]
  have h3 : bracket a (bracket b (bracket c d)) = topOnly (bracket a (bracket b (bracket c d))).ctop := by
    apply ext_coords <;> simp [bracket_eq,difference,prod,topOnly]
  have h4 : bracket (bracket a b) (bracket c d) = topOnly (bracket (bracket a b) (bracket c d)).ctop := by
    apply ext_coords <;> simp [bracket_eq,difference,prod,topOnly]
  unfold pentagon
  rw [h0,h1,h2,h3,h4]
  simp only [signed_top,top_mul]
  apply congrArg topOnly
  apply sub_eq_zero.mp
  simp [bracket_eq,difference,prod,determinant]
  ring_nf
  all_goals simp [show (2 : ZMod 2) = 0 by decide,show (4 : ZMod 2) = 0 by decide,show (6 : ZMod 2) = 0 by decide,show (8 : ZMod 2) = 0 by decide,show (10 : ZMod 2) = 0 by decide]

private def gx : U := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def gy : U := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def gz : U := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def gw : U := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def gtop : U := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩

private lemma sign_fixed {g : U} (h : g⁻¹ = g) (s : Bool) : signed s g = g := by
  cases s <;> simp [signed,h]

set_option maxRecDepth 8192 in
theorem violation (s : Fin 5 → Bool) : pentagon s gx gy gz gw ≠ 1 := by
  unfold pentagon
  have h0 : bracket (bracket (bracket gx gy) gz) gw = gtop := by simp only [bracket_eq]; decide
  have h1 : bracket (bracket gx (bracket gy gz)) gw = gtop := by simp only [bracket_eq]; decide
  have h2 : bracket gx (bracket (bracket gy gz) gw) = (1 : U) := by simp only [bracket_eq]; decide
  have h3 : bracket gx (bracket gy (bracket gz gw)) = (1 : U) := by simp only [bracket_eq]; decide
  have h4 : bracket (bracket gx gy) (bracket gz gw) = gtop := by simp only [bracket_eq]; decide
  rw [h0,h1,h2,h3,h4]
  simp only [sign_fixed (by decide : gtop⁻¹ = gtop), sign_fixed (inv_one (G := U))]
  decide

theorem counterexample : ∀ s : Fin 5 → Bool, ¬ (engelThree U ↔ ∀ x y z w : U, pentagon s x y z w = 1) := by
  intro s h
  exact violation s ((h.mp engel) gx gy gz gw)

private def coords : U ≃ (Fin 12 → ZMod 2) :=
  ⟨fun a => ![a.cx, a.cy, a.cz, a.cw, a.cxy, a.cyz, a.czw, a.cwx, a.cxyz, a.cyzw, a.czwx, a.ctop],fun b => ⟨b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8, b 9, b 10, b 11⟩,fun _ => rfl,fun b => by funext i; fin_cases i <;> rfl⟩

theorem cardinality : Nat.card U = 4096 := by
  rw [Nat.card_congr coords,Nat.card_fun]
  norm_num

end WordGroup
end OMA.S_mo_266492


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266492.main) := by
  rintro ⟨s,h⟩
  exact OMA.S_mo_266492.WordGroup.counterexample s (h OMA.S_mo_266492.WordGroup.U)
