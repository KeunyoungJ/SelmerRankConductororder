import SelmerRank.RawCentralCount
import SelmerRank.SelmerChange
import SelmerRank.ActualTwistCells

set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem exactRawSample_weighted (hC : LocalConductorInput K) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (c : ClassGroup (𝓞 K)) (X Z : ℝ) (w : IsoClass K → ℝ) :
    2 * (∑ p ∈ exactRawSample hC (chosenContent c) X Z, w (pairClass p)) =
      (Units.torsionOrder K : ℝ) * ∑ E ∈
        (centralSample ((actualConductorData hC).family negative) h correctedHeight X Z).filter
          (fun E => classContent E = c), w E := by
  rw [← exactRawSample_image hC negative h c X Z]
  let T := exactRawSample hC (chosenContent c) X Z
  let U := T.image pairClass
  change 2 * (∑ p ∈ T, w (pairClass p)) = _ * ∑ E ∈ U, w E
  rw [← Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem pairClass hp)
    (g := pairClass) (t := U) (f := fun p => w (pairClass p)),Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro E hE
  rw [Finset.sum_congr rfl (fun p hp => congrArg w (Finset.mem_filter.mp hp).2),
    Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  congr 1
  exact_mod_cast exactRawSample_fiber_card hC _ X Z E hE

theorem exactRawSample_selmer_weighted (hC : LocalConductorInput K) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (c : ClassGroup (𝓞 K)) (X Z : ℝ) (m : ℕ) (U : IsoClass K → ℝ) :
    2 * (∑ p ∈ exactRawSample hC (chosenContent c) X Z,
      U (pairClass p) * (Nat.card (SelmerClasses (shortCurve p) m) : ℝ)) =
      (Units.torsionOrder K : ℝ) * ∑ E ∈
        (centralSample ((actualConductorData hC).family negative) h correctedHeight X Z).filter
          (fun E => classContent E = c), U E * selmerSize ((actualConductorData hC).family negative) m E := by
  rw [← exactRawSample_weighted hC negative h c X Z (fun E =>
    U E * selmerSize ((actualConductorData hC).family negative) m E)]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  exact_mod_cast selmer_card_pairClass p m

/-- The half-open radial interval is expressed by two strict cutoffs. -/
theorem ind_radial_interval (x D X l u : ℝ) (hD : 0 < D) (hX : 0 < X) (hlu : l ≤ u) :
    ind (x / (X*D) ∈ Set.Ico l u) =
      ind (x < u* (X*D)) - ind (x < l*(X*D)) := by
  have hp : 0 < X*D := mul_pos hX hD
  rw [Set.mem_Ico,le_div_iff₀ hp,div_lt_iff₀ hp]
  by_cases hl : x < l*(X*D) <;> by_cases hu : x < u*(X*D)
  · simp [ind,hl,hu,not_le.mpr hl]
  · exfalso
    exact hu (hl.trans_le (mul_le_mul_of_nonneg_right hlu hp.le))
  · simp [ind,hl,hu,le_of_not_gt hl]
  · simp [ind,hl,hu]

end SelmerRank
