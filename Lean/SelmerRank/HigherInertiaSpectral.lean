import SelmerRank.HigherInertiaFixed
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-! The norm on the algebraic closure of the completion identifies
the extended valuation ring and its inertia action. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField
open scoped Classical NumberField Pointwise
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "E" => AlgebraicClosure (LocalField v)
attribute [local instance] inertiaNormedField inertiaNormedAlgebra inertiaUltra
variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure (LocalField v))
local notation "A" => (Valuation.valuationSubring (NormedField.valuation (K:=E)))

theorem inertia_above_completion :
    ValuationSubring.comap A (algebraMap F E) = (Valued.v (R:=F)).valuationSubring := by
  apply ValuationSubring.ext
  intro x
  change ‖algebraMap F E x‖ ≤ 1 ↔ _
  rw [norm_algebraMap,norm_one,mul_one,Valued.toNormedField.norm_le_one_iff]
  rfl

theorem inertia_decomposition (σ : GaloisAut F) (hσ : ∀ x, ‖σ x‖ = ‖x‖) :
    σ ∈ ValuationSubring.decompositionSubgroup F A := by
  apply MulAction.mem_stabilizer_iff.mpr
  apply ValuationSubring.ext
  intro x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change ‖σ.symm x‖ ≤ 1 ↔ ‖x‖ ≤ 1
  rw [← hσ (σ.symm x), AlgEquiv.apply_symm_apply]

theorem inertia_approximation_small (σ : GaloisAut F) (hσ : ∀ x, ‖σ x‖ = ‖x‖)
    (h : restriction i σ ∈ (inertiaPrime i).inertia (GaloisAut K))
    (x : E) (hx : ‖x‖ ≤ 1) : ‖σ x - x‖ < 1 := by
  obtain ⟨y,hy⟩ := inertia_approximation (v.denseRange_algebraMap K) i x
  have ht : ‖i y‖ ≤ 1 := by
    have H := IsUltrametricDist.norm_add_le_max x (-(x-i y))
    rw [show x + -(x-i y) = i y by ring,norm_neg] at H
    exact H.trans (max_le hx hy.le)
  have hz := inertia_global_small i v (inertia_ground_norm v i) (restriction i σ) h y ht
  rw [map_sub,restriction_commutes] at hz
  have hw := IsUltrametricDist.norm_add_le_max (σ (x-i y)) (σ (i y)-i y)
  rw [hσ,map_sub,show σ x - σ (i y) + (σ (i y)-i y) = σ x-i y by ring] at hw
  have h1 := IsUltrametricDist.norm_add_le_max (σ x-i y) (-(x-i y))
  rw [show σ x-i y + -(x-i y) = σ x-x by ring,norm_neg] at h1
  exact h1.trans_lt (max_lt (hw.trans_lt (max_lt hy hz)) hy)

theorem inertia_local_mem (σ : GaloisAut F) (hσ : ∀ x, ‖σ x‖ = ‖x‖)
    (h : restriction i σ ∈ (inertiaPrime i).inertia (GaloisAut K)) :
    (⟨σ,inertia_decomposition v σ hσ⟩ : ValuationSubring.decompositionSubgroup F A) ∈
      ValuationSubring.inertiaSubgroup F A := by
  let g : ValuationSubring.decompositionSubgroup F A := ⟨σ,inertia_decomposition v σ hσ⟩
  apply MonoidHom.mem_ker.mpr
  ext a
  obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective (R:=A) a
  change g • IsLocalRing.residue A x = IsLocalRing.residue A x
  rw [← IsLocalRing.ResidueField.residue_smul,← sub_eq_zero,← map_sub,
    IsLocalRing.residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
  exact inertia_approximation_small v i σ hσ h x x.property

end SelmerRank.HigherRecord

