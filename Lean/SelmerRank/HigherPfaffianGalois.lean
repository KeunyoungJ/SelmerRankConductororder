import SelmerRank.HigherPfaffianOrigin
import SelmerRank.QuarticHalfNaturality
import SelmerRank.PfaffianWedgePolynomial

/-! The full degree-five stabilizer, with its Galois and additive actions. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open WeierstrassCurve
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open PfaffianWeilGroup
attribute [local instance] PfaffianAdelicAction.action

variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
local notation "L" => AlgebraicClosure F
local notation "V" => (W⁄L)

omit [W.IsShortNF] [W.IsElliptic] [CharZero F] in
theorem pfaffian_point_galois (σ : GaloisAut F) (P : GeometricPoints W) :
    σ.toRingHom ∘ pfaffianPoint V P = pfaffianPoint V (galoisPointMap W σ P) := by
  cases P with
  | zero =>
    change σ.toRingHom ∘ ![0,0,0,0,1] = ![0,0,0,0,1]
    funext i
    fin_cases i <;> simp
  | some x y h =>
    change σ.toRingHom ∘ ![1,x,y,x^2,x*y] = ![1,σ x,σ y,(σ x)^2,σ x*σ y]
    funext i
    fin_cases i <;> simp

omit [W.IsShortNF] [W.IsElliptic] [CharZero F] in
theorem pfaffian_section_galois (σ : GaloisAut F) :
    σ.toRingHom ∘ SectionKernel.pfaffianSection (V).a₄ (V).a₆ =
      SectionKernel.pfaffianSection (V).a₄ (V).a₆ := by
  rw [show σ.toRingHom ∘ _ = _ from pfaffianSection_map σ.toRingHom (V).a₄ (V).a₆]
  change SectionKernel.pfaffianSection (σ (algebraMap F L W.a₄)) (σ (algebraMap F L W.a₆)) = _
  rw [σ.commutes,σ.commutes]
  rfl

theorem pfaffian_rho_add (P Q : GeometricTorsion W 5) :
    (pfaffianRho V (torsionAdd P Q)).val = (pfaffianRho V P).val * (pfaffianRho V Q).val := by
  have h := pfaffian_rho_motion V (torsionAdd P Q) 0
  have e := pfaffian_rho_motion V Q 0
  rw [add_zero] at h e
  have h' := moves_five_mul (pfaffian_rho_motion V P Q.val) e
  exact congrArg Subtype.val (pfaffian_stab_unique V _ (pfaffianRho V P * pfaffianRho V Q) _ h h')

theorem pfaffian_rho_galois (σ : GaloisAut F) (P : GeometricTorsion W 5) :
    liftGroup σ.toRingHom (pfaffianRho V P).val = (pfaffianRho V ⟨galoisPointMap W σ P.val,
      by rw [←map_nsmul,P.property,map_zero]⟩).val := by
  let a := pfaffianRho V P
  let b : PfaffianStab V := ⟨liftGroup σ.toRingHom a.val,by
    have e := PfaffianAdelicAction.smul_map σ.toRingHom a.val (SectionKernel.pfaffianSection (V).a₄ (V).a₆)
    rw [a.property,pfaffian_section_galois W] at e
    exact e.symm⟩
  have h := moves_five_map σ.toRingHom (pfaffian_rho_motion V P 0)
  rw [add_zero,pfaffian_point_galois W,pfaffian_point_galois W,map_zero] at h
  let R : GeometricTorsion W 5 := ⟨galoisPointMap W σ P.val,by rw [←map_nsmul,P.property,map_zero]⟩
  have h' := pfaffian_rho_motion V R 0
  rw [add_zero] at h'
  exact congrArg Subtype.val (pfaffian_stab_unique V b (pfaffianRho V R) _ h h')

def pfaffianTranslations :
    SectionTranslations W 5 (SectionKernel.pfaffianSection (V).a₄ (V).a₆) (fun σ => liftGroup σ.toRingHom) where
  ρ := show GeometricTorsion W 5 ≃ PfaffianStab V from pfaffianRho V
  add := pfaffian_rho_add W
  galois := pfaffian_rho_galois W

def actualTranslationFive : TranslationData W 5 (GroupFive F) (GroupFive L) (Fin 50 → F) (Fin 50 → L) :=
  translationFive _ (pfaffianTranslations W)

end SelmerRank.HigherSiegel
