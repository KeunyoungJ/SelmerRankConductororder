import SelmerRank.HigherWeilPatchVolume
import SelmerRank.HigherLocalPatches
import SelmerRank.HigherWeilRepresentation

/-! Local change of variables at every point of the two representation
groups. The section is arbitrary subject to the indicated first-order
conditions. The level-four factor uses the calibrated rational Jacobian. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400
set_option Elab.async false
noncomputable section
open MeasureTheory Set NumberField Matrix
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank.HigherWeilLocalCharts
open HigherWeilDerivative HigherWeilPatchVolume HigherWeilRepresentation

open QuadricWeilOperator in
def four : Formula 18 20 where
  index := quadricAugmentIndex
  den := @den
  act := @act
  tangent := @QuadricWeilTangent.quotientTangent
  den_map := @den_map
  act_map := @act_map
  den_zero := @den_zero
  act_dual := @act_dual

open PfaffianWeilOperator in
def five : Formula 48 50 where
  index := pfaffianAugmentIndex
  den := @den
  act := @act
  tangent := @PfaffianWeilTangent.quotientTangent
  den_map := @den_map
  act_map := @act_map
  den_zero := @den_zero
  act_dual := @act_dual

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective

open QuadricWeilCalibration in
theorem four_chart (g : QuadricWeilGroup.GroupFour F)
    (σ : (Fin 2 → F) → Fin 20 → F) (z : Fin 2 → F)
    (L : (Fin 2 → F) →L[F] (Fin 20 → F)) (hL : HasStrictFDerivAt σ L z)
    (U : Matrix (Fin 20) (Fin 2) F) (hU : ∀ u, L u = U *ᵥ u)
    (hj : jac (σ z) * U = 1) :
    Around v (QuadricLocalHaar.groupHaar v) (HigherWeilPatchVolume.orbit (WeilPairAction.four F).act σ)
      (sectionJacobian : F) g z := by
  have hc : (four.augment (σ z) U).det = (sectionJacobian : F) :=
    jac_of_rightInverse _ _ hj
  have h₁ := around_identity four (QuadricLocalPatch.patch v) σ z L hL U hU hc
    (Rat.cast_ne_zero.mpr sectionJacobian_ne)
  obtain ⟨e,he,hm⟩ := action_equiv v (WeilPairAction.four F) four_act four_det g⁻¹
  exact around_translate (WeilPairAction.four F).act_mul h₁ g e he hm

theorem five_chart (g : PfaffianWeilGroup.GroupFive F)
    (σ : (Fin 2 → F) → Fin 50 → F) (z : Fin 2 → F)
    (L : (Fin 2 → F) →L[F] (Fin 50 → F)) (hL : HasStrictFDerivAt σ L z)
    (U : Matrix (Fin 50) (Fin 2) F) (hU : ∀ u, L u = U *ᵥ u)
    {c : F} (hc : (pfaffianAugment (pfaffianTangentMatrix (σ z)) U).det = c)
    (h₀ : c ≠ 0) :
    Around v (PfaffianLocalHaar.groupHaar v) (HigherWeilPatchVolume.orbit (WeilPairAction.five F).act σ)
      (c / 5) g z := by
  have hd : (five.augment (σ z) U).det = c / 5 := by
    rw [PfaffianWeilTangent.augment_det] at hc
    rw [eq_div_iff (by norm_num : (5 : F) ≠ 0),mul_comm]
    exact hc
  have h₁ := around_identity five (PfaffianLocalPatch.patch v) σ z L hL U hU hd
    (div_ne_zero h₀ (by norm_num))
  obtain ⟨e,he,hm⟩ := action_equiv v (WeilPairAction.five F) five_act five_det g⁻¹
  exact around_translate (WeilPairAction.five F).act_mul h₁ g e he hm

end SelmerRank.HigherWeilLocalCharts
