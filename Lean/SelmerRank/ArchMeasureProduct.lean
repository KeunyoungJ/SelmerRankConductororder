import SelmerRank.ArchLocalMoment
import Mathlib.MeasureTheory.Integral.Pi

set_option autoImplicit false
noncomputable section
open MeasureTheory Set NumberField
open scoped NumberField Classical ENNReal

namespace SelmerRank

/-- Reorder two pairs of product coordinates, preserving their product
measure. This will separate the real and complex factors of Minkowski space. -/
theorem volume_preserving_pairReorder {A B : Type} [MeasureSpace A] [MeasureSpace B]
    [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)] :
    MeasurePreserving (fun p : (A × B) × (A × B) => ((p.1.1,p.2.1),(p.1.2,p.2.2))) := by
  have h₁ : MeasurePreserving (MeasurableEquiv.prodAssoc : (A × B) × (A × B) ≃ᵐ A × (B × (A × B))) :=
    volume_preserving_prodAssoc
  have h₂ : MeasurePreserving (Prod.map (id : A → A) (MeasurableEquiv.prodAssoc.symm : B × (A × B) ≃ᵐ (B × A) × B)) :=
    (MeasurePreserving.id (volume : Measure A)).prod (volume_preserving_prodAssoc (α₁ := B) (β₁ := A) (γ₁ := B)).symm
  have h₃ : MeasurePreserving (Prod.map (id : A → A) (Prod.map Prod.swap (id : B → B) : (B × A) × B → (A × B) × B)) :=
    (MeasurePreserving.id (volume : Measure A)).prod ((Measure.measurePreserving_swap (μ := (volume : Measure B)) (ν := (volume : Measure A))).prod (MeasurePreserving.id (volume : Measure B)))
  have h₄ : MeasurePreserving (Prod.map (id : A → A) (MeasurableEquiv.prodAssoc : (A × B) × B ≃ᵐ A × (B × B))) :=
    (MeasurePreserving.id (volume : Measure A)).prod volume_preserving_prodAssoc
  have h₅ : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : A × (A × (B × B)) ≃ᵐ (A × A) × (B × B)) :=
    (volume_preserving_prodAssoc (α₁ := A) (β₁ := A) (γ₁ := B × B)).symm
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

variable {K : Type} [Field K] [NumberField K]

abbrev RealPlaces (K : Type) [Field K] := {v : InfinitePlace K // v.IsReal}
abbrev ComplexPlaces (K : Type) [Field K] := {v : InfinitePlace K // v.IsComplex}

def archPlacePairs (p : ArchPair K) :
    (RealPlaces K → ℝ × ℝ) × (ComplexPlaces K → ℂ × ℂ) :=
  (fun v => (p.1.1 v,p.2.1 v),fun v => (p.1.2 v,p.2.2 v))

theorem archPlacePairs_measurePreserving :
    MeasurePreserving (archPlacePairs : ArchPair K →
      (RealPlaces K → ℝ × ℝ) × (ComplexPlaces K → ℂ × ℂ)) := by
  exact ((volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (RealPlaces K)).symm.prod
    (volume_measurePreserving_arrowProdEquivProdArrow ℂ ℂ (ComplexPlaces K)).symm).comp
    volume_preserving_pairReorder

def localAnnulusWeight {F : Type} [RCLike F] (c R σ : ℝ) (p : F × F) : ℝ :=
  (localAnnulus c R).indicator (fun x => ‖archLocalForm x.1 x.2‖^(-((Module.finrank ℝ F:ℝ)*σ))) p

theorem localAnnulusWeight_nonneg {F : Type} [RCLike F] (c R σ : ℝ) (p : F × F) :
    0 ≤ localAnnulusWeight c R σ p := by
  unfold localAnnulusWeight
  by_cases hp : p ∈ localAnnulus c R
  · rw [indicator_of_mem hp]
    exact Real.rpow_nonneg (norm_nonneg _) _
  · rw [indicator_of_notMem hp]

theorem localAnnulusWeight_integrable {F : Type} [RCLike F] (c R σ : ℝ)
    (hc : 0 < c) (hR : 0 ≤ R) (hσ : 0 < σ) (hσ' : σ < 1) :
    Integrable (localAnnulusWeight (F := F) c R σ) := by
  unfold localAnnulusWeight
  apply (integrable_indicator_iff (localAnnulus_measurable c R)).mpr
  refine ⟨(show Measurable (fun x : F × F => ‖archLocalForm x.1 x.2‖^(-((Module.finrank ℝ F:ℝ)*σ))) from
    by unfold archLocalForm; fun_prop).aestronglyMeasurable,?_⟩
  unfold HasFiniteIntegral
  simp_rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact archLocalMoment c R σ hc hR hσ hσ'

def archAnnulusWeight (c R σ : ℝ) (p : ArchPair K) : ℝ :=
  (∏ v : RealPlaces K, localAnnulusWeight c R σ ((archPlacePairs p).1 v)) *
  (∏ v : ComplexPlaces K, localAnnulusWeight c R σ ((archPlacePairs p).2 v))

theorem archAnnulusWeight_nonneg (c R σ : ℝ) (p : ArchPair K) :
    0 ≤ archAnnulusWeight c R σ p :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => localAnnulusWeight_nonneg _ _ _ _)
    (Finset.prod_nonneg fun _ _ => localAnnulusWeight_nonneg _ _ _ _)

theorem archAnnulusWeight_integrable (c R σ : ℝ)
    (hc : 0 < c) (hR : 0 ≤ R) (hσ : 0 < σ) (hσ' : σ < 1) :
    Integrable (archAnnulusWeight (K := K) c R σ) := by
  have hr : Integrable (fun x : RealPlaces K → ℝ × ℝ => ∏ v, localAnnulusWeight c R σ (x v)) :=
    Integrable.fintype_prod (fun _ => localAnnulusWeight_integrable c R σ hc hR hσ hσ')
  have hq : Integrable (fun x : ComplexPlaces K → ℂ × ℂ => ∏ v, localAnnulusWeight c R σ (x v)) :=
    Integrable.fintype_prod (fun _ => localAnnulusWeight_integrable c R σ hc hR hσ hσ')
  exact archPlacePairs_measurePreserving.integrable_comp_of_integrable (hr.mul_prod hq)

end SelmerRank
