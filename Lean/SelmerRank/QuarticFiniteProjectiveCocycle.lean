import SelmerRank.QuarticSelmerSplitting
import SelmerRank.ProjectiveAdjoint

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Matrix Matrix.ProjGenLinGroup WeierstrassCurve
open scoped Classical MatrixGroups

namespace SelmerRank.QuarticDescent
open QuarticPoint
variable {K : Type} [Field K] [NumberField K] (p : Pair K)
local notation "W" => shortCurve p
local notation "Kbar" => AlgebraicClosure K

theorem finiteTorsion : Finite (GeometricTorsion W 2) := by
  obtain ⟨h,_⟩ := trivialQuarticStabilizer_card _ _ (geometricCanonicalQuartic_nonsingular p)
  let : Finite (MulAction.stabilizer (PGL(Fin 2,Kbar))ᵐᵒᵖ (geometricCanonicalQuartic p)) := h
  exact Finite.of_injective _ (geometricQuarticStabilizerTorsionEquiv p).symm.injective

omit [NumberField K] in
theorem torsion_x_mem_field (W₀ : WeierstrassCurve K) (c₀ : TorsionCocycle W₀ 2)
    (x y : Kbar) (h : (W₀⁄Kbar).toAffine.Nonsingular x y)
    (ht : 2 • (Affine.Point.some x y h)=0) : x ∈ cocycleField c₀ := by
  rw [cocycleField,IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have he := (mem_cocyclePerm_ker_iff c₀ σ).mp hσ
  have hp := he.2 ⟨Affine.Point.some x y h,ht⟩
  change Affine.Point.some (σ x) (σ y) _ = Affine.Point.some x y h at hp
  exact (Affine.Point.some.injEq .. |>.mp hp).1

theorem projectiveCocycle_mem_range (c : TorsionCocycle W 2) (σ : GaloisAut K) :
    projectiveCocycle p c σ ∈ (ProjGenLinGroup.map (n:=Fin 2) (algebraMap (↥(cocycleField c)) Kbar)).range := by
  unfold projectiveCocycle
  generalize hgen : (⟨c.val σ,c.torsion σ⟩ : Torsion (W⁄Kbar)) = P
  rcases P with ⟨P,hP⟩
  cases P with
  | zero => exact ⟨1,by rw [map_one]; exact (rho_zero _).symm⟩
  | some x y h =>
    have hy : y=0 := by
      rw [twoTorsion_y_eq _ h hP]
      simp [shortCurve]
    subst y
    have hx := torsion_x_mem_field W c x 0 h hP
    let r : ↥(cocycleField c) := ⟨x,hx⟩
    let A : ↥(cocycleField c) := algebraMap K (↥(cocycleField c)) p.val.1
    let m := quarticRootTranslation A r
    have hm : m.map (algebraMap (↥(cocycleField c)) Kbar)=quarticRootTranslation ((W⁄Kbar).a₄) x := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j
      · rfl
      · change (algebraMap (↥(cocycleField c)) Kbar) (2*r^2+A) = 2*x^2+algebraMap K Kbar p.val.1
        rw [map_add,map_mul,map_pow,map_ofNat,←IsScalarTower.algebraMap_apply K (↥(cocycleField c)) Kbar]
        rfl
      · simp [m,quarticRootTranslation]
      · rfl
    have hd : m.det≠0 := by
      intro hz
      have he := congrArg (algebraMap (↥(cocycleField c)) Kbar) hz
      rw [RingHom.map_det] at he
      change (m.map (algebraMap (↥(cocycleField c)) Kbar)).det = algebraMap (↥(cocycleField c)) Kbar 0 at he
      rw [hm,map_zero,quarticRootTranslation_det,neg_eq_zero] at he
      have hroot := (shortPoint_equation (W⁄Kbar) x 0 h).symm
      simp only [zero_pow (by decide : 2≠0),shortRhs] at hroot
      exact cubicRoot_derivative_ne_zero _ _ _ (canonical_nonsingular (W⁄Kbar)) hroot he
    let g := GeneralLinearGroup.mkOfDetNeZero m hd
    refine ⟨ProjGenLinGroup.mk g,?_⟩
    rw [rho_some,ProjGenLinGroup.map_mk]
    congr 1
    apply Units.ext
    exact hm

theorem projectiveCocycle_restrict_eq (c : TorsionCocycle W 2) [IsGalois K (↥(cocycleField c))] (σ τ : GaloisAut K)
    (h : AlgEquiv.restrictNormalHom (cocycleField c) σ = AlgEquiv.restrictNormalHom (cocycleField c) τ) :
    projectiveCocycle p c σ=projectiveCocycle p c τ := by
  have hker : τ⁻¹*σ ∈ (AlgEquiv.restrictNormalHom (cocycleField c)).ker := by
    change AlgEquiv.restrictNormalHom (cocycleField c) (τ⁻¹*σ)=1
    rw [map_mul,map_inv,h,inv_mul_cancel]
  let : Finite (GeometricTorsion W 2) := finiteTorsion p
  rw [IntermediateField.restrictNormalHom_ker,cocycleField_fixingSubgroup] at hker
  have hv : c.val (τ⁻¹*σ)=0 := ((mem_cocyclePerm_ker_iff c _).mp hker).1
  have he := c.cocycle τ (τ⁻¹*σ)
  rw [show τ*(τ⁻¹*σ)=σ by group,hv,map_zero,add_zero] at he
  exact congrArg (rho (W⁄Kbar)) (Subtype.ext he)

def finiteCocycle (c : TorsionCocycle W 2) [IsGalois K (↥(cocycleField c))] (τ : ↥(cocycleField c) ≃ₐ[K] ↥(cocycleField c)) : PGL(Fin 2,↥(cocycleField c)) :=
  (projectiveCocycle_mem_range p c
    ((AlgEquiv.restrictNormalHom_surjective Kbar τ).choose)).choose

theorem finiteCocycle_spec (c : TorsionCocycle W 2) [IsGalois K (↥(cocycleField c))] (σ : GaloisAut K) :
    ProjGenLinGroup.map (algebraMap (↥(cocycleField c)) Kbar) (finiteCocycle p c (AlgEquiv.restrictNormalHom (cocycleField c) σ)) =
      projectiveCocycle p c σ := by
  unfold finiteCocycle
  rw [(projectiveCocycle_mem_range p c _).choose_spec]
  apply projectiveCocycle_restrict_eq p c
  exact (AlgEquiv.restrictNormalHom_surjective Kbar (AlgEquiv.restrictNormalHom (cocycleField c) σ)).choose_spec

theorem finiteCocycle_mul (c : TorsionCocycle W 2) [IsGalois K (↥(cocycleField c))] (σ τ : ↥(cocycleField c) ≃ₐ[K] ↥(cocycleField c)) :
    finiteCocycle p c (σ*τ) =
      finiteCocycle p c σ * ProjGenLinGroup.map σ.toRingHom (finiteCocycle p c τ) := by
  obtain ⟨s,rfl⟩ := AlgEquiv.restrictNormalHom_surjective Kbar σ
  obtain ⟨t,rfl⟩ := AlgEquiv.restrictNormalHom_surjective Kbar τ
  apply projectiveLinear_map_injective (algebraMap (↥(cocycleField c)) Kbar)
  rw [←map_mul (AlgEquiv.restrictNormalHom (cocycleField c)),finiteCocycle_spec,map_mul,finiteCocycle_spec,
    projectiveCocycle_mul]
  congr 1
  rw [map_comp_apply,conjugate,←finiteCocycle_spec p c t,map_comp_apply]
  have he : (algebraMap (↥(cocycleField c)) Kbar).comp ((AlgEquiv.restrictNormalHom (cocycleField c)) s).toRingHom =
      s.toRingHom.comp (algebraMap (↥(cocycleField c)) Kbar) := RingHom.ext (fun x => AlgEquiv.restrictNormalHom_apply (cocycleField c) s x)
  rw [he]

theorem finiteCocycle_one (c : TorsionCocycle W 2) [IsGalois K (↥(cocycleField c))] : finiteCocycle p c (1 : ↥(cocycleField c) ≃ₐ[K] ↥(cocycleField c))=1 := by
  apply projectiveLinear_map_injective (algebraMap (↥(cocycleField c)) Kbar)
  rw [←map_one (AlgEquiv.restrictNormalHom (cocycleField c) (K₁:=Kbar)),finiteCocycle_spec,projectiveCocycle]
  rw [map_one]
  have he : (⟨c.val 1,c.torsion 1⟩ : Torsion (W⁄Kbar))=⟨0,by simp⟩ :=
    Subtype.ext (cocycle_val_one c)
  rw [he,rho_zero]

end SelmerRank.QuarticDescent
