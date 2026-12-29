import SelmerRank.HigherQuadricOrigin
import SelmerRank.QuarticHalfNaturality
import SelmerRank.QuadricWedgePolynomial

/-! The full degree-four stabilizer, with its Galois and additive actions. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open WeierstrassCurve
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup
attribute [local instance] QuadricAdelicAction.action

variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
local notation "L" => AlgebraicClosure F
local notation "V" => (W⁄L)

omit [W.IsShortNF] [W.IsElliptic] [CharZero F] in
theorem quadric_point_galois (σ : GaloisAut F) (P : GeometricPoints W) :
    σ.toRingHom ∘ quadricPoint V P = quadricPoint V (galoisPointMap W σ P) := by
  cases P with
  | zero =>
    change σ.toRingHom ∘ ![0,0,0,1] = ![0,0,0,1]
    funext i
    fin_cases i <;> simp
  | some x y h =>
    change σ.toRingHom ∘ ![1,x,y,x^2] = ![1,σ x,σ y,(σ x)^2]
    funext i
    fin_cases i <;> simp

omit [W.IsShortNF] [W.IsElliptic] [CharZero F] in
theorem quadric_section_galois (σ : GaloisAut F) :
    σ.toRingHom ∘ SectionKernel.quadricSection (V).a₄ (V).a₆ =
      SectionKernel.quadricSection (V).a₄ (V).a₆ := by
  rw [show σ.toRingHom ∘ _ = _ from quadricSection_map σ.toRingHom (V).a₄ (V).a₆]
  change SectionKernel.quadricSection (σ (algebraMap F L W.a₄)) (σ (algebraMap F L W.a₆)) = _
  rw [σ.commutes,σ.commutes]
  rfl

theorem quadric_rho_add (P Q : GeometricTorsion W 4) :
    (quadricRho V (torsionAdd P Q)).val = (quadricRho V P).val * (quadricRho V Q).val := by
  have h := quadric_rho_motion V (torsionAdd P Q) 0
  have e := quadric_rho_motion V Q 0
  rw [add_zero] at h e
  have h' := moves_four_mul (quadric_rho_motion V P Q.val) e
  exact congrArg Subtype.val (quadric_stab_unique V _ (quadricRho V P * quadricRho V Q) _ h h')

theorem quadric_rho_galois (σ : GaloisAut F) (P : GeometricTorsion W 4) :
    liftGroup σ.toRingHom (quadricRho V P).val = (quadricRho V ⟨galoisPointMap W σ P.val,
      by rw [←map_nsmul,P.property,map_zero]⟩).val := by
  let a := quadricRho V P
  let b : QuadricStab V := ⟨liftGroup σ.toRingHom a.val,by
    have e := QuadricAdelicAction.smul_map σ.toRingHom a.val (SectionKernel.quadricSection (V).a₄ (V).a₆)
    rw [a.property,quadric_section_galois W] at e
    exact e.symm⟩
  have h := moves_four_map σ.toRingHom (quadric_rho_motion V P 0)
  rw [add_zero,quadric_point_galois W,quadric_point_galois W,map_zero] at h
  let R : GeometricTorsion W 4 := ⟨galoisPointMap W σ P.val,by rw [←map_nsmul,P.property,map_zero]⟩
  have h' := quadric_rho_motion V R 0
  rw [add_zero] at h'
  exact congrArg Subtype.val (quadric_stab_unique V b (quadricRho V R) _ h h')

def quadricTranslations :
    SectionTranslations W 4 (SectionKernel.quadricSection (V).a₄ (V).a₆) (fun σ => liftGroup σ.toRingHom) where
  ρ := show GeometricTorsion W 4 ≃ QuadricStab V from quadricRho V
  add := quadric_rho_add W
  galois := quadric_rho_galois W

def actualTranslationFour : TranslationData W 4 (GroupFour F) (GroupFour L) (Fin 20 → F) (Fin 20 → L) :=
  translationFour _ (quadricTranslations W)

end SelmerRank.HigherSiegel
