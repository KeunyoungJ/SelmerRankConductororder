import SelmerRank.HigherPfaffianReal
import SelmerRank.HigherQuadricRealDivision
import SelmerRank.EllipticNorm

/-! A real quadratic twist inside the complex curve. Conjugation fixes
the original real points and negates the image of the twisted points. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherSiegel
variable (W : WeierstrassCurve ℝ) [W.IsShortNF] [W.IsElliptic]

def realMirror : WeierstrassCurve ℝ := ⟨0,0,0,W.a₄,-W.a₆⟩

instance realMirrorShort : (realMirror W).IsShortNF := ⟨rfl,rfl,rfl⟩

omit [W.IsElliptic] in
theorem real_mirror_delta : (realMirror W).Δ = W.Δ := by
  rw [Δ_of_isShortNF,Δ_of_isShortNF]
  simp [realMirror]

instance realMirrorElliptic : (realMirror W).IsElliptic :=
  ⟨by rw [real_mirror_delta]; exact WeierstrassCurve.IsElliptic.isUnit⟩

def realMirrorChange : VariableChange ℂ := ⟨Units.mk0 Complex.I Complex.I_ne_zero,0,0,0⟩

omit [W.IsElliptic] in
theorem real_mirror_change : realMirrorChange • (W⁄ℂ) = (realMirror W)⁄ℂ := by
  ext
  all_goals simp [realMirrorChange,realMirror,variableChange_a₁,variableChange_a₂,
    variableChange_a₃,variableChange_a₄,variableChange_a₆,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  · rw [show (-Complex.I)^4 = 1 by rw [show (4:ℕ)=2*2 by rfl,pow_mul,neg_sq,Complex.I_sq];norm_num]
    simp
  · rw [show (-Complex.I)^6 = -1 by rw [show (6:ℕ)=2*3 by rfl,pow_mul,neg_sq,Complex.I_sq];norm_num]
    simp

def realMirrorMap : (realMirror W).toAffine.Point →+ (W⁄ℂ).toAffine.Point :=
  let : (W⁄ℂ).IsElliptic := by
    change (W.map (algebraMap ℝ ℂ)).IsElliptic
    infer_instance
  ((Affine.Point.equivOfEq (real_mirror_change W).symm).trans
    (Affine.Point.equivVariableChange (W⁄ℂ) realMirrorChange)).toAddMonoidHom.comp
      (finiteExtensionPointMap (realMirror W))

theorem real_mirror_injective : Function.Injective (realMirrorMap W) :=
  by
    let : (W⁄ℂ).IsElliptic := by
      change (W.map (algebraMap ℝ ℂ)).IsElliptic
      infer_instance
    exact ((Affine.Point.equivOfEq (real_mirror_change W).symm).trans
      (Affine.Point.equivVariableChange (W⁄ℂ) realMirrorChange)).injective.comp
        (finiteExtensionPointMap_injective (realMirror W))

theorem real_mirror_affine {x y : ℝ} (hn : (realMirror W).toAffine.Nonsingular x y) :
    ∃ h' : (W⁄ℂ).toAffine.Nonsingular (-x) (-Complex.I*y),
      realMirrorMap W (.some x y hn) = .some _ _ h' := by
  let : (W⁄ℂ).IsElliptic := by
    change (W.map (algebraMap ℝ ℂ)).IsElliptic
    infer_instance
  have h₀ : (realMirrorChange • (W⁄ℂ)).toAffine.Nonsingular (x:ℂ) (y:ℂ) :=
    (real_mirror_change W).symm ▸
      (Affine.baseChange_nonsingular (realMirror W).toAffine (Algebra.ofId ℝ ℂ).injective x y).mpr hn
  have hh := Affine.equation_iff_nonsingular.mp
    ((Affine.variableChange_equation (W⁄ℂ).toAffine realMirrorChange _ _).mpr
      (Affine.equation_iff_nonsingular.mpr h₀))
  have h₁ : (W⁄ℂ).toAffine.Nonsingular (-x) (-Complex.I*y) := by
    simpa [realMirrorChange,pow_succ Complex.I 2,Complex.I_sq] using hh
  refine ⟨h₁,?_⟩
  unfold realMirrorMap
  rw [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom]
  erw [AddEquiv.trans_apply,Affine.Point.equivOfEq_some,Affine.Point.equivVariableChange_some,Affine.Point.some.injEq]
  simp [realMirrorChange,pow_succ Complex.I 2,Complex.I_sq]

theorem real_mirror_conj (P : (realMirror W).toAffine.Point) :
    finiteExtensionGaloisMap W Complex.conjAe (realMirrorMap W P) = -(realMirrorMap W P) := by
  cases P with
  | zero =>
    rw [show (Affine.Point.zero : (realMirror W).toAffine.Point) = 0 from rfl,map_zero,map_zero,neg_zero]
  | some x y hn =>
    obtain ⟨h,e⟩ := real_mirror_affine W hn
    rw [e,Affine.Point.neg_some]
    change Affine.Point.some (Complex.conjAe (-x)) (Complex.conjAe (-Complex.I*y)) _ = _
    erw [Affine.Point.some.injEq]
    simp [Affine.negY,WeierstrassCurve.baseChange,WeierstrassCurve.map]

theorem real_mirror_disjoint {P : W.toAffine.Point} {Q : (realMirror W).toAffine.Point}
    (h : finiteExtensionPointMap W P = realMirrorMap W Q) : 2 • Q = 0 := by
  let : Algebra.IsQuadraticExtension ℝ ℂ := ⟨Complex.finrank_real_complex⟩
  have e := (finiteExtensionPointMap_fixed W _).mp ⟨P,h⟩ Complex.conjAe
  rw [real_mirror_conj] at e
  apply real_mirror_injective W
  rw [map_nsmul,map_zero,two_nsmul,←neg_eq_iff_add_eq_zero]
  exact e

theorem real_twist_torsion_injection (n : ℕ)
    (S : Type) (f : S → (realMirror W).toAffine.Point)
    (hf : ∀ x, n • f x = 0) (hi : ∀ x y, 2 • (f x-f y) = 0 → x = y) :
    Nonempty (({P : W.toAffine.Point // n • P = 0} × S) ↪
      {T : (W⁄ℂ).toAffine.Point // n • T = 0}) := by
  refine ⟨⟨fun z => ⟨finiteExtensionPointMap W z.1.val + realMirrorMap W (f z.2),by
    rw [nsmul_add,←map_nsmul,←map_nsmul,z.1.property,hf,map_zero,map_zero,zero_add]⟩,?_⟩⟩
  rintro ⟨P,x⟩ ⟨R,y⟩ h
  have e : finiteExtensionPointMap W P.val + realMirrorMap W (f x) =
      finiteExtensionPointMap W R.val + realMirrorMap W (f y) := congrArg Subtype.val h
  have a : finiteExtensionPointMap W (R.val-P.val) = realMirrorMap W (f x-f y) := by
    rw [map_sub,map_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm,add_comm (realMirrorMap W (f x)), e,add_comm])
  have b := hi x y (real_mirror_disjoint W a)
  subst y
  exact Prod.ext (Subtype.ext (finiteExtensionPointMap_injective W (add_right_cancel e))) rfl

theorem real_four_card_le :
    Nat.card {P : W.toAffine.Point // 4 • P = 0} ≤ 8 := by
  let V := W⁄ℂ
  let : V.IsShortNF := ⟨by simp [V,WeierstrassCurve.baseChange,WeierstrassCurve.map],
    by simp [V,WeierstrassCurve.baseChange,WeierstrassCurve.map],
    by simp [V,WeierstrassCurve.baseChange,WeierstrassCurve.map]⟩
  let : V.IsElliptic := by
    change (W.map (algebraMap ℝ ℂ)).IsElliptic
    infer_instance
  obtain ⟨U,hU,h₄⟩ := real_four_seed (realMirror W)
  let f := fun b : Bool => if b then U else 0
  obtain ⟨i⟩ := real_twist_torsion_injection W 4 Bool f (by intro b; cases b <;> simp [f,h₄])
    (by intro x y h; cases x <;> cases y <;> simp [f,hU] at h ⊢)
  have h := shortGeometricMultiplication_products V 2 0 0
  let : Finite {T : (W⁄ℂ).toAffine.Point // 4 • T = 0} := h.2.1
  have he := Nat.card_le_card_of_injective i i.injective
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] at he
  have hc : Nat.card {T : (W⁄ℂ).toAffine.Point // 4 • T = 0} = 16 := by simpa using h.2.2
  omega

theorem real_five_card_eq :
    Nat.card {P : W.toAffine.Point // 5 • P = 0} = 5 := by
  let V := W⁄ℂ
  let : V.IsShortNF := ⟨by simp [V,WeierstrassCurve.baseChange,WeierstrassCurve.map],
    by simp [V,WeierstrassCurve.baseChange,WeierstrassCurve.map],
    by simp [V,WeierstrassCurve.baseChange,WeierstrassCurve.map]⟩
  let : V.IsElliptic := by
    change (W.map (algebraMap ℝ ℂ)).IsElliptic
    infer_instance
  let S := {Q : (realMirror W).toAffine.Point // 5 • Q = 0}
  obtain ⟨i⟩ := real_twist_torsion_injection W 5 S Subtype.val (fun x => x.property)
    (by
      intro x y h
      have e : 5 • (x.val-y.val) = 0 := by rw [nsmul_sub,x.property,y.property,sub_zero]
      have e₀ : x.val-y.val = 0 := by
        calc
          _ = (2*2+1:ℕ) • (x.val-y.val) := by rw [add_nsmul,mul_nsmul,h,nsmul_zero,one_nsmul,zero_add]
          _ = 0 := e
      exact Subtype.ext (sub_eq_zero.mp e₀))
  have h := shortGeometricMultiplication_products V 0 0 1
  let : Finite {T : (W⁄ℂ).toAffine.Point // 5 • T = 0} := h.2.1
  let : Finite ({P : W.toAffine.Point // 5 • P = 0} × S) := Finite.of_injective i i.injective
  let : Finite {P : W.toAffine.Point // 5 • P = 0} := Finite.of_injective
    (fun x => (x,⟨0,nsmul_zero _⟩) : {P : W.toAffine.Point // 5 • P = 0} → _ × S)
    (fun _ _ h => congrArg Prod.fst h)
  let : Finite S := Finite.of_injective
    (fun x => (⟨0,nsmul_zero _⟩,x) : S → {P : W.toAffine.Point // 5 • P = 0} × S)
    (fun _ _ h => congrArg Prod.snd h)
  have he := Nat.card_le_card_of_injective i i.injective
  rw [Nat.card_prod] at he
  have hc : Nat.card {T : (W⁄ℂ).toAffine.Point // 5 • T = 0} = 25 := by simpa using h.2.2
  have h₁ := real_five_card W
  have h₂ := real_five_card (realMirror W)
  exact le_antisymm (by nlinarith) h₁

end SelmerRank.HigherSiegel
