import SelmerRank.QuarticWeilDomain

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Topology

namespace SelmerRank.QuarticPoint
open QuarticPGLChart QuarticArchChart
variable {K : Type} [Field K] [NumberField K]

variable (v : FinitePrime K)

/-- The local invariant gauge in either projective chart is the coordinate
volume divided by the square of the normalized determinant absolute value. -/
def quarticWeilChartMass (U : Set (Fin 3 → LocalIntegers v))
    (m : (Fin 3 → LocalIntegers v) → Matrix (Fin 2) (Fin 2) (LocalIntegers v)) : ℝ :=
  ∫ x in U, ‖((m x).det : LocalField v)‖⁻¹^2 ∂localVectorHaar v 3

theorem quarticWeilChartMass_eq (U : Set (Fin 3 → LocalIntegers v))
    (m : (Fin 3 → LocalIntegers v) → Matrix (Fin 2) (Fin 2) (LocalIntegers v))
    (hU : MeasurableSet U) (hu : ∀ x ∈ U, IsUnit (m x).det) :
    quarticWeilChartMass v U m = (localVectorHaar v 3).real U := by
  have hh (x : Fin 3 → LocalIntegers v) (hx : x ∈ U) :
      ‖((m x).det : LocalField v)‖⁻¹^2 = (1:ℝ) := by
    have hn := (hu x hx).ne_zero
    have he : localNatOrder v (m x).det = 0 := by
      by_contra h
      have hv : (m x).det ∈ localResidueIdeal v 1 :=
        (localResidueIdeal_iff v 1 _).mpr (.inr (Nat.pos_of_ne_zero h))
      rw [localResidueIdeal_one] at hv
      exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (hu x hx)
        ((IsLocalRing.residue_eq_zero_iff _).mpr hv)
    rw [localField_norm_integral v _ hn,he]
    norm_num
  rw [quarticWeilChartMass,setIntegral_congr_fun hU hh,setIntegral_const,smul_eq_mul,mul_one]

/-- These two disjoint charts cover U_v by quarticLocalUChartHomeomorph.
In the second chart the two columns have been swapped, so the sign of
the determinant changes while the gauge remains unchanged. -/
def quarticWeilLocalMass : ℝ :=
  quarticWeilChartMass v (quarticLocalChart0 v) quarticChartMatrix0 +
    quarticWeilChartMass v (quarticLocalChart1 v) quarticChartMatrix1

theorem quarticWeilLocalMass_eq :
    quarticWeilLocalMass v = 1 - (primeNorm v)⁻¹^2 := by
  rw [quarticWeilLocalMass,quarticWeilChartMass_eq _ _ _
      (quarticLocalChart0_isClopen v).isOpen.measurableSet (fun x hx => quarticLocalChart0_det_unit v ⟨x,hx⟩),
    quarticWeilChartMass_eq _ _ _
      (quarticLocalChart1_isClopen v).isOpen.measurableSet (fun x hx => quarticLocalChart1_det_unit v ⟨x,hx⟩),
    quarticLocalChart_volume_sum]

theorem quarticWeilLocalMass_orbit (n : ℕ) (hn : 1 ≤ n) :
    (Nat.card (QuarticLocalUIndex v n):ℝ)/primeNorm v^(n*3) = quarticWeilLocalMass v := by
  rw [quarticWeilLocalMass_eq,quarticLocalUIndex_mass v n hn]

theorem quarticWeilLocalMass_product :
    (∏' v : FinitePrime K, quarticWeilLocalMass v) =
      (1536:ℝ)^Module.finrank ℚ K * ∏' v : FinitePrime K, quarticLocalPushforwardFactor v := by
  rw [quarticHaarFactor_global K]
  exact tprod_congr quarticWeilLocalMass_eq

end SelmerRank.QuarticPoint
