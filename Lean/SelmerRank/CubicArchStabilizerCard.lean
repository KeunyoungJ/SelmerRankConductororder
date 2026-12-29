import SelmerRank.CubicArchFlex
import SelmerRank.CubicArchVolume
import SelmerRank.CubicShellSupport

/-!
Stabilizers of the determinant-normalized ternary cubic section in ar166 and ar193.
A projective element fixing infinity is trivial.  Each other element is uniquely
determined by the finite flex it sends to infinity.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

noncomputable section
open Matrix MulOpposite NumberField MulAction
open scoped Classical NumberField MatrixGroups

namespace SelmerRank.CubicFlex
variable {F : Type} [Field F]

def rhs (A B x : F) := x^3 + A*x + B

def psi (A B x : F) := 3*x^4 + 6*A*x^2 + 12*B*x - A^2

def form (A B x y z : F) := x^3 + A*x*z^2 + B*z^3 - y^2*z

abbrev sectionModel (A B : F) :=
  TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates A B)

theorem section_eval (A B x y z : F) :
    (sectionModel A B).evalAt x y z = form A B x y z := by
  simp [sectionModel,TernaryCubic.evalAt_ofCoordinates,cubicWeierstrassCoordinates,form]
  ring

theorem preserves (A B : F) (g : GL (Fin 3) F)
    (hg : (sectionModel A B).transform g.val = sectionModel A B) (x y z : F) :
    form A B (g.val 0 0*x+g.val 0 1*y+g.val 0 2*z)
      (g.val 1 0*x+g.val 1 1*y+g.val 1 2*z)
      (g.val 2 0*x+g.val 2 1*y+g.val 2 2*z) = g.val.det * form A B x y z := by
  have h := congrArg (fun f : TernaryCubic F => f.evalAt x y z) hg
  rw [TernaryCubic.evalAt_transform,section_eval,section_eval] at h
  rw [←h,mul_inv_cancel_left₀ g.det_ne_zero]

theorem scalar_entries (g h : GL (Fin 3) F) (he : ProjGenLinGroup.mk g = ProjGenLinGroup.mk h) :
    ∃ u : F, ∀ i j, u * g.val i j = h.val i j := by
  obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp he
  have hs : (GeneralLinearGroup.scalar (Fin 3) u).val = (u:F) • (1 : Matrix (Fin 3) (Fin 3) F) := by
    ext i j
    simp [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply]
  have hm := congrArg Units.val hu
  rw [Units.val_mul,hs,mul_smul_comm,Matrix.mul_one] at hm
  exact ⟨u,fun i j => congrArg (fun m : Matrix (Fin 3) (Fin 3) F => m i j) hm⟩

variable [CharZero F]

theorem fixes_infinity (A B : F) (g : GL (Fin 3) F)
    (hg : (sectionModel A B).transform g.val = sectionModel A B)
    (hz : g.val 2 1 = 0) : ProjGenLinGroup.mk g = 1 := by
  have h := preserves A B g hg
  have hx : g.val 0 1 = 0 := by
    have h0 := h 0 1 0
    simp [form,hz] at h0
    exact h0
  simp only [form,hx,hz,zero_mul,add_zero] at h
  have hd : g.val 1 1 ^ 2 * g.val 2 2 = g.val.det := by
    linear_combination h 0 0 1 - h 0 1 1 / 2 - h 0 (-1) 1 / 2
  have hk : g.val 1 1 ≠ 0 := by
    intro he
    exact g.det_ne_zero (by rw [←hd,he]; ring)
  have hw : g.val 2 2 ≠ 0 := by
    intro he
    exact g.det_ne_zero (by rw [←hd,he]; ring)
  have hc : g.val 2 0 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hk)
    linear_combination h 1 0 0 - h 1 1 0 / 2 - h 1 (-1) 0 / 2
  simp only [hc,zero_mul,zero_add] at h
  have hv : g.val 1 2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hk hw)
    linear_combination h 0 (-1) 1 / 4 - h 0 1 1 / 4
  simp only [hv,zero_mul,add_zero] at h
  have hb : g.val 1 0 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hk hw)
    linear_combination h 1 (-1) 1 / 4 - h 1 1 1 / 4
  have hdet : g.val.det = g.val 0 0 * g.val 1 1 * g.val 2 2 := by
    rw [Matrix.det_fin_three,hx,hz,hb,hc,hv]
    ring
  have ha : g.val 0 0 = g.val 1 1 := by
    apply mul_right_cancel₀ (mul_ne_zero hk hw)
    linear_combination -hd-hdet
  have hw' : g.val 2 2 = g.val 1 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hk)
    have h0 := h 1 0 0
    rw [ha] at h0
    linear_combination hd - h0
  simp only [hb,ha,hw',zero_mul,zero_add] at h
  have hu : g.val 0 2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hk)
    linear_combination h 1 0 1 / 6 + h (-1) 0 1 / 6 - h 0 0 1 / 3
  symm
  rw [←map_one (ProjGenLinGroup.mk : GL (Fin 3) F →* PGL(Fin 3,F))]
  refine ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨Units.mk0 _ hk,?_⟩
  rw [one_mul]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,hx,hz,hb,hc,hv,ha,hw',hu]

omit [CharZero F] in
theorem psi_eq (A B x : F) : psi A B x = 12*x*rhs A B x - (3*x^2+A)^2 := by
  unfold psi rhs
  ring

omit [CharZero F] in
theorem rhs_ne (A B x : F) (hD : 4*A^3+27*B^2 ≠ 0) (h : psi A B x = 0) :
    rhs A B x ≠ 0 := by
  intro he
  rw [psi_eq,he,mul_zero,zero_sub,neg_eq_zero] at h
  have ha : A = -3*x^2 := by linear_combination eq_zero_of_pow_eq_zero h
  have hb : B = 2*x^3 := by unfold rhs at he; linear_combination he - x*ha
  apply hD
  rw [ha,hb]
  ring

def sl (A x y : F) := (3*x^2+A)/(2*y)

theorem slope (A B x y : F) (hD : 4*A^3+27*B^2 ≠ 0) (h : psi A B x = 0)
    (he : y^2 = rhs A B x) :
    y ≠ 0 ∧ 2*y*sl A x y = 3*x^2+A ∧ sl A x y ^ 2 = 3*x := by
  have hy : y ≠ 0 := fun hz => rhs_ne A B x hD h (by rw [←he,hz]; ring)
  refine ⟨hy,by unfold sl; field_simp,?_⟩
  rw [psi_eq,←he] at h
  unfold sl
  field_simp
  linear_combination -h

theorem flex_of_line (A B x y a b D : F) (hd : D ≠ 0)
    (h : ∀ t, form A B (x+a*t) (y+b*t) 1 = D * t^3) :
    psi A B x = 0 ∧ y^2 = rhs A B x := by
  unfold form at h
  have he : y^2 = rhs A B x := by unfold rhs; linear_combination -h 0
  have h3 : a^3 = D := by
    linear_combination h 2 / 6 - h 1 / 2 + h 0 / 2 - h (-1) / 6
  have ha : a ≠ 0 := fun hz => hd (by rw [←h3,hz]; ring)
  have h1 : a*(3*x^2+A) = 2*y*b := by
    linear_combination h 1 / 2 - h (-1) / 2 - h3
  have h2 : 3*x*a^2 = b^2 := by
    linear_combination h 1 / 2 + h (-1) / 2 - h 0
  refine ⟨?_,he⟩
  rw [psi_eq,←he]
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  linear_combination 4*y^2*h2 - (a*(3*x^2+A)+2*y*b)*h1

theorem finite_image (A B : F) (g : GL (Fin 3) F)
    (hg : (sectionModel A B).transform g.val = sectionModel A B)
    (hz : g.val 2 1 ≠ 0) :
    ∃ x y, psi A B x = 0 ∧ y^2 = rhs A B x ∧
      g.val 0 1 = x * g.val 2 1 ∧ g.val 1 1 = y * g.val 2 1 := by
  let x := g.val 0 1 / g.val 2 1
  let y := g.val 1 1 / g.val 2 1
  let a := g.val 0 0 - x*g.val 2 0
  let b := g.val 1 0 - y*g.val 2 0
  have hx : g.val 0 1 = x * g.val 2 1 := (div_mul_cancel₀ _ hz).symm
  have hy : g.val 1 1 = y * g.val 2 1 := (div_mul_cancel₀ _ hz).symm
  have h (t : F) : form A B (x+a*t) (y+b*t) 1 = g.val.det*t^3 := by
    let u := (1-g.val 2 0*t)/g.val 2 1
    have h0 := preserves A B g hg t u 0
    rw [show g.val 0 0*t+g.val 0 1*u+g.val 0 2*0 = x+a*t by
          rw [hx]; unfold u a; field_simp; ring,
        show g.val 1 0*t+g.val 1 1*u+g.val 1 2*0 = y+b*t by
          rw [hy]; unfold u b; field_simp; ring,
        show g.val 2 0*t+g.val 2 1*u+g.val 2 2*0 = 1 by unfold u; field_simp; ring,
        show form A B t u 0 = t^3 by unfold form; ring] at h0
    exact h0
  obtain ⟨h1,h2⟩ := flex_of_line A B x y a b _ g.det_ne_zero h
  exact ⟨x,y,h1,h2,hx,hy⟩

/-- With local coordinates t = X - x Z and u = Y - y Z - m t,
the new coordinates are 2yt + xu, -(4y²Z + 2ymt + yu), u. -/
def trans (x y m : F) : Matrix (Fin 3) (Fin 3) F :=
  !![2*y-x*m,x,x*(m*x-3*y);
     -y*m,-y,y*(m*x-3*y);
     -m,1,m*x-y]

omit [CharZero F] in
theorem trans_det (x y m : F) : (trans x y m).det = (2*y)^3 := by
  simp [trans,Matrix.det_fin_three]
  ring

omit [CharZero F] in
theorem trans_identity (A B x y m : F) (he : y^2 = rhs A B x)
    (hm : 2*y*m = 3*x^2+A) (hs : m^2 = 3*x) (t u z : F) :
    form A B (2*y*t + x*u) (-(4*y^2*z+2*y*m*t+y*u)) u =
      (2*y)^3 * form A B (x*z+t) (y*z+m*t+u) z := by
  have ha : A = 2*y*m-3*x^2 := by linear_combination -hm
  have hb : B = y^2-x^3-A*x := by unfold rhs at he; linear_combination -he
  unfold form
  rw [hb,ha]
  linear_combination (8*y^3*z*t^2-4*y^2*u*t^2)*hs

theorem trans_preserves (A B x y m : F) (hy : y ≠ 0) (he : y^2 = rhs A B x)
    (hm : 2*y*m = 3*x^2+A) (hs : m^2 = 3*x) :
    (sectionModel A B).transform (trans x y m) = sectionModel A B := by
  apply TernaryCubic.eq_of_evalAt
  intro X Y Z
  rw [TernaryCubic.evalAt_transform,trans_det,section_eval,section_eval]
  let t := X-x*Z
  let u := Y-y*Z-m*t
  have h := trans_identity A B x y m he hm hs t u Z
  rw [show x*Z+t = X by unfold t; ring,show y*Z+m*t+u = Y by unfold u; ring] at h
  have hn : (2*y)^3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero (by norm_num) hy)
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel_left₀ hn,←h]
  congr 1 <;> simp [trans,u,t] <;> ring

abbrev Flex (A B : F) := {p : F × F // psi A B p.1 = 0 ∧ p.2^2 = rhs A B p.1}

abbrev Stab (A B : F) := stabilizer (PGL(Fin 3,F))ᵐᵒᵖ (sectionModel A B)

def lift (A B : F) (hD : 4*A^3+27*B^2 ≠ 0) (p : Flex A B) : GL (Fin 3) F :=
  GeneralLinearGroup.mkOfDetNeZero (trans p.val.1 p.val.2 (sl A p.val.1 p.val.2)) (by
    rw [trans_det]
    exact pow_ne_zero 3 (mul_ne_zero (by norm_num)
      (slope A B _ _ hD p.property.1 p.property.2).1))

theorem lift_preserves (A B : F) (hD : 4*A^3+27*B^2 ≠ 0) (p : Flex A B) :
    (sectionModel A B).transform (lift A B hD p).val = sectionModel A B := by
  obtain ⟨hy,hm,hs⟩ := slope A B _ _ hD p.property.1 p.property.2
  exact trans_preserves A B _ _ _ hy p.property.2 hm hs

def ofFlex (A B : F) (hD : 4*A^3+27*B^2 ≠ 0) : Option (Flex A B) → Stab A B
  | none => 1
  | some p => ⟨op (ProjGenLinGroup.mk (lift A B hD p)), by
      rw [mem_stabilizer_iff,cubicProjective_smul_mk]
      exact lift_preserves A B hD p⟩

theorem ofFlex_ne_one (A B : F) (hD : 4*A^3+27*B^2 ≠ 0) (p : Flex A B) :
    ofFlex A B hD (some p) ≠ 1 := by
  intro he
  have h : ProjGenLinGroup.mk (1 : GL (Fin 3) F) = ProjGenLinGroup.mk (lift A B hD p) :=
    (map_one _).trans (congrArg (fun g : Stab A B => g.val.unop) he.symm)
  obtain ⟨u,hu⟩ := scalar_entries _ _ h
  have h0 : u * (1 : Matrix (Fin 3) (Fin 3) F) 2 1 = 1 := hu 2 1
  simp at h0

theorem ofFlex_injective (A B : F) (hD : 4*A^3+27*B^2 ≠ 0) :
    Function.Injective (ofFlex A B hD) := by
  rintro (_|p) (_|q) he
  · rfl
  · exact False.elim (ofFlex_ne_one A B hD q he.symm)
  · exact False.elim (ofFlex_ne_one A B hD p he)
  have h : ProjGenLinGroup.mk (lift A B hD p) = ProjGenLinGroup.mk (lift A B hD q) :=
    congrArg (fun g : Stab A B => g.val.unop) he
  obtain ⟨u,hu⟩ := scalar_entries _ _ h
  have h1 : u * 1 = 1 := hu 2 1
  have hx : u * p.val.1 = q.val.1 := hu 0 1
  have hy : u * (-p.val.2) = -q.val.2 := hu 1 1
  rw [mul_one] at h1
  rw [h1,one_mul] at hx hy
  exact congrArg some (Subtype.ext (Prod.ext hx (neg_injective hy)))

theorem ofFlex_surjective (A B : F) (hD : 4*A^3+27*B^2 ≠ 0) :
    Function.Surjective (ofFlex A B hD) := by
  intro g
  obtain ⟨H,hH⟩ := ProjGenLinGroup.mk_surjective (g.val.unop)⁻¹
  have hf : (sectionModel A B).transform H.val = sectionModel A B := by
    rw [←cubicProjective_smul_mk,hH,op_inv,op_unop]
    exact inv_smul_eq_iff.mpr g.property.symm
  by_cases hz : H.val 2 1 = 0
  · refine ⟨none,Subtype.ext (unop_injective ?_)⟩
    have h0 := fixes_infinity A B H hf hz
    rw [hH,inv_eq_one] at h0
    exact h0.symm
  obtain ⟨x,y,hp,he,hx,hy⟩ := finite_image A B H hf hz
  let p : Flex A B := ⟨(x,y),hp,he⟩
  let G := lift A B hD p
  have ho : (G*H).val 2 1 = 0 := by
    rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_three,hx,hy]
    change -sl A x y*(x*H.val 2 1) + 1*(y*H.val 2 1) + (sl A x y*x-y)*H.val 2 1 = 0
    ring
  have hm : (sectionModel A B).transform (G*H).val = sectionModel A B := by
    rw [Units.val_mul,←TernaryCubic.transform_mul,lift_preserves A B hD p,hf]
  have h0 := fixes_infinity A B (G*H) hm ho
  rw [map_mul,hH,mul_inv_eq_one] at h0
  exact ⟨some p,Subtype.ext (unop_injective h0)⟩

def equiv (A B : F) (hD : 4*A^3+27*B^2 ≠ 0) :
    Option (Flex A B) ≃ Stab A B :=
  Equiv.ofBijective (ofFlex A B hD) ⟨ofFlex_injective A B hD,ofFlex_surjective A B hD⟩

/-- The abscissae for which the two finite flexes are rational over F. -/
abbrev Roots (A B : F) := {x : F // psi A B x = 0 ∧ ∃ y : F, y^2 = rhs A B x}

def signs (A B : F) (u : Roots A B × Bool) : Flex A B :=
  ⟨(u.1.val,if u.2 then u.1.property.2.choose else -u.1.property.2.choose),
    u.1.property.1,by
      split
      · exact u.1.property.2.choose_spec
      · rw [neg_sq]; exact u.1.property.2.choose_spec⟩

theorem signs_bijective (A B : F) (hD : 4*A^3+27*B^2 ≠ 0) : Function.Bijective (signs A B) := by
  constructor
  · rintro ⟨x,b⟩ ⟨y,c⟩ he
    have hx : x = y := Subtype.ext (congrArg (fun p : Flex A B => p.val.1) he)
    subst y
    have hn := (slope A B _ _ hD x.property.1 x.property.2.choose_spec).1
    have hy := congrArg (fun p : Flex A B => p.val.2) he
    have hne := neg_ne_self.mpr hn
    cases b <;> cases c <;> first | rfl | simp [signs,hne,hne.symm] at hy
  · rintro ⟨⟨x,y⟩,hx,hy⟩
    let r : Roots A B := ⟨x,hx,⟨y,hy⟩⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans r.property.2.choose_spec.symm) with h|h
    · exact ⟨(r,true),Subtype.ext (Prod.ext rfl h.symm)⟩
    · exact ⟨(r,false),Subtype.ext (Prod.ext rfl h.symm)⟩

theorem stab_card (A B : F) (hD : 4*A^3+27*B^2 ≠ 0) :
    Nat.card (Stab A B) = Nat.card (Roots A B) * 2 + 1 := by
  let : Finite (Stab A B) := cubicSection_stabilizer_finite A B
  let : Finite (Option (Flex A B)) := Finite.of_equiv _ (equiv A B hD).symm
  let : Finite (Flex A B) := Finite.of_injective some (fun _ _ h => Option.some.inj h)
  let : Fintype (Flex A B) := Fintype.ofFinite _
  rw [←Nat.card_congr (equiv A B hD),Nat.card_eq_fintype_card,Fintype.card_option,
    ←Nat.card_eq_fintype_card,←Nat.card_congr (Equiv.ofBijective _ (signs_bijective A B hD)),
    Nat.card_prod,show Nat.card Bool = 2 by simp]

open Polynomial

def poly (A B : F) : F[X] :=
  3*X^4 + C (6*A)*X^2 + C (12*B)*X - C (A^2)

theorem poly_degree (A B : F) : (poly A B).natDegree = 4 := by
  unfold poly
  compute_degree!

omit [CharZero F] in
theorem poly_eval (A B x : F) : (poly A B).eval x = psi A B x := by
  simp [poly,psi]

omit [CharZero F] in
theorem poly_deriv (A B x : F) : (derivative (poly A B)).eval x = 12*rhs A B x := by
  unfold poly
  rw [derivative_sub,derivative_C]
  simp [derivative_mul,rhs]
  ring

theorem complex_roots (A B : ℂ) (hD : 4*A^3+27*B^2 ≠ 0) :
    Nat.card (Roots A B) = 4 := by
  have hn : poly A B ≠ 0 := by
    intro h
    have := poly_degree A B
    rw [h,natDegree_zero] at this
    contradiction
  have hs : (poly A B).Separable := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro x
    rw [coe_aeval_eq_eval,poly_eval,poly_deriv]
    by_cases h : psi A B x = 0
    · exact Or.inr (mul_ne_zero (by norm_num) (rhs_ne A B x hD h))
    · exact Or.inl h
  let e : Roots A B ≃ (poly A B).rootSet ℂ := Equiv.subtypeEquiv (Equiv.refl ℂ) (by
    intro x
    rw [mem_rootSet_of_ne hn,coe_aeval_eq_eval,poly_eval]
    exact and_iff_left (IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < 2)))
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree hs (IsAlgClosed.splits _),poly_degree]

open Filter

theorem real_exists (A B : ℝ) : Nonempty (Roots A B) := by
  by_cases ha : A = 0
  · subst A
    by_cases hb : 0 ≤ B
    · exact ⟨⟨0,by simp [psi],Real.sqrt B,by simpa [rhs] using Real.sq_sqrt hb⟩⟩
    let P : ℝ[X] := X^3+C (4*B)
    have hd : P.natDegree = 3 := by unfold P; compute_degree!
    obtain ⟨x,hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (show Odd P.natDegree by rw [hd]; exact ⟨1,rfl⟩)
    have he : x^3+4*B = 0 := by simpa [IsRoot.def,P] using hx
    refine ⟨⟨x,?_,Real.sqrt (rhs 0 B x),Real.sq_sqrt ?_⟩⟩
    · unfold psi; linear_combination 3*x*he
    · unfold rhs; linarith
  have hp : 0 < (poly A B).degree :=
    natDegree_pos_iff_degree_pos.mp (by rw [poly_degree]; decide)
  have hl : (poly A B).leadingCoeff = 3 := by
    rw [leadingCoeff,poly_degree]
    unfold poly
    compute_degree!
  have ht := (poly A B).tendsto_atTop_of_leadingCoeff_nonneg hp (by rw [hl]; norm_num)
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.eventually_gt_atTop 0)).exists
  have h0 : (poly A B).eval 0 < 0 := by simpa [poly_eval,psi] using sq_pos_of_ne_zero ha
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hb.le (poly A B).continuous.continuousOn
    (show (0:ℝ) ∈ Set.Icc ((poly A B).eval 0) ((poly A B).eval b) from ⟨h0.le,hb'.le⟩)
  have hx' : 0 < x := hx.1.lt_of_ne (fun h => h0.ne (h ▸ he))
  change (poly A B).eval x = 0 at he
  rw [poly_eval] at he
  refine ⟨⟨x,he,Real.sqrt _,Real.sq_sqrt ?_⟩⟩
  rw [psi_eq,sub_eq_zero] at he
  exact nonneg_of_mul_nonneg_right (he.symm ▸ sq_nonneg (3*x^2+A)) (by positivity : 0 < 12*x)

theorem real_larger (A B : ℝ) (hD : 4*A^3+27*B^2 ≠ 0)
    (x : Roots A B) (z : ℝ) (hz : x.val < z) : 0 < psi A B z := by
  obtain ⟨y,hy⟩ := x.property.2
  obtain ⟨_,hm,hs⟩ := slope A B _ _ hD x.property.1 hy
  let m := sl A x.val y
  have hx : 0 ≤ x.val := by nlinarith [sq_nonneg (sl A x.val y)]
  let t := z-x.val
  have ht : 0 < t := sub_pos.mpr hz
  have he : psi A B (x.val+t) = psi A B x.val +
      t*(3*(2*y+m*t)^2+3*x.val*t^2+3*t^3) := by
    unfold psi m
    unfold rhs at hy
    linear_combination -12*t*hy-6*t^2*hm-3*t^3*hs
  rw [show z = x.val+t by unfold t; ring,he,x.property.1,zero_add]
  positivity

theorem real_roots (A B : ℝ) (hD : 4*A^3+27*B^2 ≠ 0) :
    Nat.card (Roots A B) = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,real_exists A B⟩
  intro x y
  apply Subtype.ext
  apply le_antisymm
  · exact le_of_not_gt fun h => (real_larger A B hD y _ h).ne' x.property.1
  · exact le_of_not_gt fun h => (real_larger A B hD x _ h).ne' y.property.1

omit [CharZero F] in
theorem roots_congr {F' : Type} [Field F'] (e : F ≃+* F') (A B : F) :
    Nat.card (Roots A B) = Nat.card (Roots (e A) (e B)) := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e.toEquiv ?_
  intro x
  have h1 : psi (e A) (e B) (e x) = e (psi A B x) := by simp [psi,map_ofNat]
  have h2 : rhs (e A) (e B) (e x) = e (rhs A B x) := by simp [rhs]
  change _ ↔ psi (e A) (e B) (e x) = 0 ∧ ∃ y, y^2 = rhs (e A) (e B) (e x)
  rw [h1,h2,map_eq_zero_iff e e.injective]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨e y,by rw [←map_pow,hy]⟩
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := e.surjective y
    exact ⟨z,e.injective (by rw [map_pow,hy])⟩

end SelmerRank.CubicFlex

namespace SelmerRank

open CubicSiegel CubicFlex
variable {K : Type} [Field K] [NumberField K]

theorem cubicSection_stabilizer_card_real (A B : ℝ) (hD : 4*A^3+27*B^2 ≠ 0) :
    Nat.card (stabilizer (PGL(Fin 3,ℝ))ᵐᵒᵖ
      (TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates A B))) = 3 := by
  rw [stab_card A B hD,real_roots A B hD]

theorem cubicSection_stabilizer_card_complex (A B : ℂ) (hD : 4*A^3+27*B^2 ≠ 0) :
    Nat.card (stabilizer (PGL(Fin 3,ℂ))ᵐᵒᵖ
      (TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates A B))) = 9 := by
  rw [stab_card A B hD,complex_roots A B hD]

theorem cubicSection_stabilizer_card (v : InfinitePlace K) (A B : v.Completion)
    (hD : 4*A^3+27*B^2 ≠ 0) :
    Nat.card (stabilizer (PGL(Fin 3,v.Completion))ᵐᵒᵖ
      (TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates A B))) = 3^v.mult := by
  let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
  rw [stab_card A B hD]
  rcases v.isReal_or_isComplex with hr|hc
  · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hr
    have hd : 4*(e A)^3+27*(e B)^2 ≠ 0 := by
      simpa only [map_add,map_mul,map_ofNat,map_pow] using (map_ne_zero_iff e e.injective).mpr hD
    rw [roots_congr e,real_roots _ _ hd,hr.mult_eq_one]
    norm_num
  · let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hc
    have hd : 4*(e A)^3+27*(e B)^2 ≠ 0 := by
      simpa only [map_add,map_mul,map_ofNat,map_pow] using (map_ne_zero_iff e e.injective).mpr hD
    rw [roots_congr e,complex_roots _ _ hd,hc.mult_eq_two]
    norm_num

def cubicArchStabilizerEquiv (r : ArchSpace K) :
    stabilizer (CubicArchGroup K) r ≃
      (∀ v : InfinitePlace K, stabilizer (PGL(Fin 3,v.Completion))ᵐᵒᵖ (r v)) where
  toFun s v := ⟨s.val v,congrFun s.property v⟩
  invFun t := ⟨fun v => (t v).val,funext fun v => (t v).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cubicArchSection_stabilizer_card (A B : ∀ v : InfinitePlace K, v.Completion)
    (hD : ∀ v, 4*(A v)^3+27*(B v)^2 ≠ 0) :
    Nat.card (stabilizer (CubicArchGroup K) (fun v =>
      TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates (A v) (B v)))) =
        3^(Module.finrank ℚ K) := by
  rw [Nat.card_congr (cubicArchStabilizerEquiv _),Nat.card_pi]
  simp_rw [fun v => cubicSection_stabilizer_card v _ _ (hD v),
    Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]

local instance cubicStabNormed (v : InfinitePlace K) : NontriviallyNormedField v.Completion where
  toNormedField := inferInstance
  non_trivial := ⟨2,by rw [quarticArchWindow_norm_two]; norm_num⟩

namespace CubicArchVolume

theorem shellRepresentative_stabilizer_card (v : InfinitePlace K) (c : v.Completion) (hc : c ≠ 0)
    (p : Fin 2 → v.Completion) (hD : 4*(p 0)^3+27*(p 1)^2 ≠ 0) :
    Nat.card (stabilizer (PGL(Fin 3,v.Completion))ᵐᵒᵖ (shellRepresentative c p)) = 3^v.mult := by
  let G := GeneralLinearGroup.mkOfDetNeZero (scaleMatrix c) (scaleMatrix_det c hc)
  have he : shellRepresentative c p = op (ProjGenLinGroup.mk G) • model p :=
    (cubicProjective_smul_mk G _).symm
  exact (Nat.card_congr (stabilizerEquivStabilizer he).toEquiv).symm.trans
    (cubicSection_stabilizer_card v _ _ hD)

end CubicArchVolume

namespace CubicPoint
open QuarticPoint CubicArchVolume

theorem cubicShellSection_stabilizer_card_place (p : ArchPair K) (hp : archRegular p)
    (s : ℝ) (hs : 0 < s) (v : InfinitePlace K) :
    Nat.card (stabilizer (PGL(Fin 3,v.Completion))ᵐᵒᵖ (cubicShellSection p s v)) = 3^v.mult := by
  let c := quarticArchReal v s
  have hc : c ≠ 0 := (map_ne_zero _).mpr hs.ne'
  let q := ![archCompletionOfMixed v p.1,archCompletionOfMixed v p.2]
  have hD := archPairCurve_elliptic p (fun v => (hp v).2.2) v
  rw [WeierstrassCurve.isElliptic_iff,isUnit_iff_ne_zero,WeierstrassCurve.Δ_of_isShortNF] at hD
  have he : cubicShellSection p s v = shellRepresentative c q := (shellRepresentative_eq c hc q).symm
  rw [he]
  exact shellRepresentative_stabilizer_card v c hc q (mul_ne_zero_iff.mp hD).2

theorem cubicShellSection_stabilizer_card (p : ArchPair K) (hp : archRegular p)
    (s : ℝ) (hs : 0 < s) :
    Nat.card (stabilizer (CubicArchGroup K) (cubicShellSection p s)) = 3^(Module.finrank ℚ K) := by
  rw [Nat.card_congr (cubicArchStabilizerEquiv _),Nat.card_pi]
  simp_rw [cubicShellSection_stabilizer_card_place p hp s hs,
    Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]

end CubicPoint

theorem cubicArchEmbed_stabilizer_card (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (f : TernaryCubic K) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0) :
    Nat.card (stabilizer (CubicArchGroup K) (archEmbed f)) = 3^(Module.finrank ℚ K) := by
  obtain ⟨u,hu⟩ := cubicArchSection_normalized v₀ hInv f hd
  refine (Nat.card_congr (stabilizerEquivStabilizer hu.symm).toEquiv).symm.trans
    (cubicArchSection_stabilizer_card _ _ ?_)
  intro v
  have hn := (map_ne_zero_iff (algebraMap K v.Completion) (algebraMap K v.Completion).injective).mpr
    (cubicNormalizedPair f hd).property
  simpa only [map_add,map_mul,map_pow,map_ofNat] using hn

end SelmerRank
