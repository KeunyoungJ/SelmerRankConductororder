import SelmerRank.QuarticLocalComparison

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix Matrix.ProjGenLinGroup WeierstrassCurve MulOpposite
open scoped Classical MatrixGroups

namespace SelmerRank.QuarticPoint
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

section Geometric
variable [IsAlgClosed F]

theorem halfPGL_same_double {A B : W.toAffine.Point} (hd : 2 • B = 2 • A)
    (he : halfPGL W B = halfPGL W A) : B = A := by
  rw [halfMatrix_diff W A B hd] at he
  have hr := mul_left_cancel (he.trans (mul_one (halfPGL W A)).symm)
  exact sub_eq_zero.mp (congrArg Subtype.val (rho_injective W (hr.trans (rho_zero W).symm)))

/-- Every transporter from a point model to the canonical quartic is the
matrix of a geometric half of that point. -/
theorem halfPGL_surjective (P : W.toAffine.Point) (g : PGL(Fin 2,F))
    (hg : op g • pointModel W P = canonical W) :
    ∃ A : W.toAffine.Point, 2 • A = P ∧ halfPGL W A = g := by
  obtain ⟨B,hB⟩ := geometric_doubling_surjective W P
  change 2 • B = P at hB
  have hb := halfPGL_spec W B
  rw [hB] at hb
  let s : Stabilizer W := ⟨op ((halfPGL W B)⁻¹*g),by
    change op ((halfPGL W B)⁻¹*g) • canonical W = canonical W
    rw [op_mul,mul_smul,←hb,op_inv,inv_smul_smul,hg,hb]⟩
  let T := equiv W s
  have hr : rho W T = (halfPGL W B)⁻¹*g := by
    rw [rho,show T = equiv W s from rfl,Equiv.symm_apply_apply]
    rfl
  have ht : 2 • (B+T.val) = 2 • B := by rw [nsmul_add,T.property,add_zero]
  refine ⟨B+T.val,ht.trans hB,?_⟩
  rw [halfMatrix_diff W B _ ht,show (⟨B+T.val-B,_⟩ : Torsion W) = T from
    Subtype.ext (add_sub_cancel_left B T.val),hr,mul_inv_cancel_left]

theorem halfPGL_ratio_eq_iff (A B A' B' : W.toAffine.Point)
    (ha : 2 • A' = 2 • A) (hb : 2 • B' = 2 • B) :
    halfPGL W A' * (halfPGL W B')⁻¹ = halfPGL W A * (halfPGL W B)⁻¹ ↔
      A'-B' = A-B := by
  rw [halfMatrix_diff W A A' ha,halfMatrix_diff W B B' hb,
    mul_inv_eq_iff_eq_mul,mul_assoc,inv_mul_cancel_left,mul_right_inj,(rho_injective W).eq_iff,
    Subtype.ext_iff]
  change A'-A = B'-B ↔ A'-B' = A-B
  constructor
  · intro he
    rw [show A'-B' = (A'-A) - (B'-B) + (A-B) by abel, he, sub_self,zero_add]
  · intro he
    rw [show A'-A = (A'-B') - (A-B) + (B'-B) by abel, he, sub_self,zero_add]

end Geometric

local notation "L" => AlgebraicClosure F
local notation "j" => algebraMap F L
local notation "V" => (W⁄L)

omit [W.IsShortNF] [W.IsElliptic] in
theorem pointModel_baseChange (P : W.toAffine.Point) :
    (pointModel W P).map j = pointModel V (rationalPointMap W P) := by
  cases P with
  | zero => exact trivialQuartic_map j _ _
  | some x y h =>
    change (pointQuartic W.a₄ x y).map j = pointQuartic (V).a₄ (j x) (j y)
    simp [pointQuartic,BinaryQuartic.map,map_mul,map_pow,map_neg,map_sub,map_ofNat]

theorem halfPGL_ratio_fixed (P Q : W.toAffine.Point) (A B : GeometricPoints W)
    (ha : 2 • A = rationalPointMap W P) (hb : 2 • B = rationalPointMap W Q) :
    projectiveLinearFixed (halfPGL V A * (halfPGL V B)⁻¹) ↔ A-B ∈ Set.range (rationalPointMap W) := by
  rw [rationalPointMap_range_iff_fixed]
  apply forall_congr'
  intro σ
  have hA : 2 • galoisPointMap W σ A = 2 • A := by
    rw [← map_nsmul,ha,galoisPointMap_rational]
  have hB : 2 • galoisPointMap W σ B = 2 • B := by
    rw [← map_nsmul,hb,galoisPointMap_rational]
  rw [map_mul,map_inv,map_sub]
  have hm (R : GeometricPoints W) : ProjGenLinGroup.map σ.toRingHom (halfPGL V R) =
      halfPGL V (galoisPointMap W σ R) := halfPGL_map W σ.toAlgHom R
  rw [hm,hm]
  exact halfPGL_ratio_eq_iff V A B _ _ hA hB

theorem pointModel_transport_iff (P Q : W.toAffine.Point) (B : GeometricPoints W)
    (hb : 2 • B = rationalPointMap W Q) (g : PGL(Fin 2,F)) :
    op g • pointModel W P = pointModel W Q ↔
      ∃ A : GeometricPoints W, 2 • A = rationalPointMap W P ∧
        halfPGL V A = ProjGenLinGroup.map j g * halfPGL V B := by
  have hB := halfPGL_spec V B
  rw [hb] at hB
  rw [← (BinaryQuartic.map_injective j).eq_iff,transform_map,pointModel_baseChange,pointModel_baseChange,
    ← (MulAction.injective (op (halfPGL V B))).eq_iff,hB,←mul_smul,←op_mul]
  refine ⟨halfPGL_surjective V _ _,?_⟩
  rintro ⟨A,ha,he⟩
  rw [←he,←ha]
  exact halfPGL_spec V A

/-- Over the original field, projective transporters from the model of
P to the model of Q correspond to halves of their difference. -/
def pointModelTransportEquiv (P Q : W.toAffine.Point) :
    {R : W.toAffine.Point // 2 • R = P-Q} ≃
      {g : (PGL(Fin 2,F))ᵐᵒᵖ // g • pointModel W P = pointModel W Q} := by
  let B := (geometric_doubling_surjective V (rationalPointMap W Q)).choose
  have hb : 2 • B = rationalPointMap W Q :=
    (geometric_doubling_surjective V (rationalPointMap W Q)).choose_spec
  let D := {R : W.toAffine.Point // 2 • R = P-Q}
  let A (R : D) := rationalPointMap W R.val + B
  have ha (R : D) : 2 • A R = rationalPointMap W P := by
    rw [show A R = _ from rfl,nsmul_add,←map_nsmul,R.property,map_sub,hb,sub_add_cancel]
  let T (R : D) := halfPGL V (A R) * (halfPGL V B)⁻¹
  have hfix (R : D) : projectiveLinearFixed (T R) :=
    (halfPGL_ratio_fixed W P Q _ _ (ha R) hb).mpr ⟨R.val,(add_sub_cancel_right _ _).symm⟩
  let g (R : D) := ((projectiveLinear_fixed_iff_range _).mp (hfix R)).choose
  have hg (R : D) : ProjGenLinGroup.map j (g R) = T R :=
    ((projectiveLinear_fixed_iff_range _).mp (hfix R)).choose_spec
  have hs (R : D) : op (g R) • pointModel W P = pointModel W Q := by
    apply (pointModel_transport_iff W P Q B hb (g R)).mpr
    exact ⟨A R,ha R,by rw [hg]; unfold T; rw [inv_mul_cancel_right]⟩
  refine Equiv.ofBijective (fun R : D => ⟨op (g R),hs R⟩) ⟨?_,?_⟩
  · intro R S he
    have he' : g R = g S := op_injective (congrArg Subtype.val he)
    have he'' : T R = T S := by rw [←hg,←hg,he']
    have hh := halfPGL_same_double V ((ha R).trans (ha S).symm) (mul_right_cancel he'')
    exact Subtype.ext (rationalPointMap_injective W (add_right_cancel hh))
  · rintro ⟨g',hg'⟩
    obtain ⟨C,hc,hC⟩ := (pointModel_transport_iff W P Q B hb g'.unop).mp hg'
    have hT : halfPGL V C * (halfPGL V B)⁻¹ = ProjGenLinGroup.map j g'.unop := by
      rw [hC,mul_inv_cancel_right]
    have hf : projectiveLinearFixed (halfPGL V C * (halfPGL V B)⁻¹) :=
      (projectiveLinear_fixed_iff_range _).mpr ⟨g'.unop,hT.symm⟩
    obtain ⟨R,hR⟩ := (halfPGL_ratio_fixed W P Q C B hc hb).mp hf
    have hr : 2 • R = P-Q := by
      apply rationalPointMap_injective W
      rw [map_nsmul,hR,nsmul_sub,hc,hb,map_sub]
    let R' : D := ⟨R,hr⟩
    have har : A R' = C := by
      change rationalPointMap W R + B = C
      rw [hR,sub_add_cancel]
    refine ⟨R',Subtype.ext (unop_injective (projectiveLinear_base_injective (F:=F) ?_))⟩
    change ProjGenLinGroup.map j (g R') = ProjGenLinGroup.map j g'.unop
    rw [hg]
    unfold T
    rw [har,hT]

theorem pointModel_equivalent_iff (P Q : W.toAffine.Point) :
    (∃ g : (PGL(Fin 2,F))ᵐᵒᵖ, g • pointModel W P = pointModel W Q) ↔
      P-Q ∈ (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range := by
  let e := pointModelTransportEquiv W P Q
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨(e.symm ⟨g,hg⟩).val,(e.symm ⟨g,hg⟩).property⟩
  · rintro ⟨R,hR⟩
    exact ⟨(e ⟨R,hR⟩).val,(e ⟨R,hR⟩).property⟩

def pointModelStabilizerEquiv (P : W.toAffine.Point) :
    MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ (pointModel W P) ≃ Torsion W := by
  have e := (pointModelTransportEquiv W P P).symm
  rw [sub_self] at e
  exact e

end SelmerRank.QuarticPoint
