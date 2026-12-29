import SelmerRank.HigherPfaffianHyperplane
import SelmerRank.HigherPfaffianMove
import SelmerRank.PfaffianQuadraticFactor

/-! Transport of the projective zero set and its hyperplane
sections under a change of the two matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open PfaffianWeilGroup HigherLocalModels
attribute [local instance] PfaffianAdelicAction.action
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

theorem pfaffian_image_geometry [IsAlgClosed F] [Infinite F] (x : Fin 50 → F)
    (g : GroupFive F) (hg : g • SectionKernel.pfaffianSection W.a₄ W.a₆ = x) :
    PfaffianFiniteHyperplaneIntersections (pfaffianCoordinateModel x) ∧
      PfaffianInfiniteCurve (pfaffianCoordinateModel x) := by
  obtain ⟨a,rfl⟩ := project_surjective g
  let f := a.val.2.val.mulVecLin
  let e := (a.val.2⁻¹).val.mulVecLin
  have hf : Function.Injective f := mulVec_injective_of_det_ne_zero a.val.2.det_ne_zero
  have he : Function.Injective e := mulVec_injective_of_det_ne_zero (a.val.2⁻¹).det_ne_zero
  have h₁ (u : Fin 5 → F) (hu : pointFive x u) :
      pointFive (SectionKernel.pfaffianSection W.a₄ W.a₆) (e u) := by
    have hm : MovesFive (project a)⁻¹ u (e u) := ⟨a⁻¹,map_inv _ _,1,one_ne_zero,(one_smul _ _).symm⟩
    rw [←hg] at hu
    simpa only [inv_smul_smul] using moves_five_point hm _ hu
  have h₂ (u : Fin 5 → F) (hu : pointFive (SectionKernel.pfaffianSection W.a₄ W.a₆) u) :
      pointFive x (f u) := by
    have hm : MovesFive (project a) u (f u) := ⟨a,rfl,1,one_ne_zero,(one_smul _ _).symm⟩
    rw [←hg]
    exact moves_five_point hm _ hu
  constructor
  · intro l hl
    have hn : l.comp f ≠ 0 := by
      intro hz
      apply hl
      apply LinearMap.ext
      intro u
      have h := LinearMap.congr_fun hz (e u)
      rw [LinearMap.comp_apply,LinearMap.zero_apply] at h
      have hh : f (e u) = u := by
        unfold f e
        rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
          mulVec_mulVec,show a.val.2.val * (a.val.2⁻¹).val = 1 from a.val.2.val_inv,one_mulVec]
      rw [hh] at h
      exact h
    apply Set.Finite.of_finite_image (f:=Projectivization.map e he) _ (Projectivization.map_injective e he).injOn
    apply (pfaffian_section_hyperplane W (l.comp f) hn).subset
    apply projectiveImage_map_subset
    rintro u ⟨hu,hlu⟩
    refine ⟨h₁ u hu,?_⟩
    rw [LinearMap.comp_apply,show f (e u)=u from by
      unfold f e
      rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
        mulVec_mulVec,show a.val.2.val * (a.val.2⁻¹).val = 1 from a.val.2.val_inv,one_mulVec]]
    exact hlu
  · apply ((pfaffian_section_infinite W).image (Projectivization.map_injective f hf).injOn).mono
    exact projectiveImage_map_subset f hf _ _ (fun u hu => h₂ u hu)

end SelmerRank.HigherSiegel
