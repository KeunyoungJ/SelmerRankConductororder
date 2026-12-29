import SelmerRank.HigherPfaffianOrbitGoals
import SelmerRank.HigherPfaffianUnitSoluble
import SelmerRank.HigherSwanDyadicBound
import SelmerRank.ManuscriptVojta
import SelmerRank.RootSignProduct

/-! The conductor and the local points at level five are supplied by the
project's division-field and Pfaffian calculations. For both rank theorems
instantiate `R` with the local epsilon signs, using the same choice in the
stability, Kramer–Tunnell and parity hypotheses. `root_sign_product` then
identifies the matching sign with the global product. -/
set_option autoImplicit false
noncomputable section
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open QuarticPoint

variable {K : Type} [Field K] [NumberField K]

/-- Selmer averages. The sign parameter is unused in the Selmer averages. -/
theorem mean_orbit_conductor
    (hA : AbsolutePointHeightBound K)
    (hP : WildPotentialInput (local_conductor_complete K))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (negative : IsoClass K → Bool)
    (hBrauer : BrauerRestrictionInput K) :
    MeanGoal ((actualConductorData (local_conductor_complete K)).family negative) := by
  exact mean_direct_orbit (swan_positive_direct K) hA hP C hf hBW negative
    (five_local_point_direct K) hBrauer

/-- Rank bounds with Sha finiteness. The two-division field is where Sha finiteness is needed.
The parity conclusion concerns the rank over the original field. -/
theorem rank_orbit_conductor
    (R : LocalRootNumberInput (local_conductor_complete K))
    (hA : AbsolutePointHeightBound K)
    (hR : LocalBadSignStability R)
    (hP : WildPotentialInput (local_conductor_complete K))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hBrauer : BrauerRestrictionInput K)
    (hKT : KramerTunnellSignInput R)
    (hSha : PointShaFinitenessInput)
    (hpar : ∀ E, ShaPrimaryOnTwoDivisionField_actualMultiplication E →
      (-1 : ℝ) ^ classRank K E = (∏ᶠ v, bitSign (finiteRootBit R E v)) *
        ∏ _v : NumberField.InfinitePlace K, (-1 : ℝ)) :
    RankGoal (rootFamily R) := by
  apply rank_direct_orbit (swan_positive_direct K) R hA hR hP C hf hBW
    (five_local_point_direct K) hBrauer (kramer_of_sign_identity R hKT) hSha
  intro E hE
  rw [root_sign_product]
  exact hpar E hE

/-- Rank bounds without Sha finiteness. The Vojta hypothesis covers all sections off the boundary.
Use quadratic extension parity for the 2-primary Selmer corank and, over
totally real fields, absolute parity for the 5-primary Selmer corank. -/
theorem relative_rank_orbit_conductor
    (R : LocalRootNumberInput (local_conductor_complete K))
    (hA : ManuscriptVojta K)
    (hR : LocalBadSignStability R)
    (hP : WildPotentialInput (local_conductor_complete K))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hBrauer : BrauerRestrictionInput K)
    (hKT : KramerTunnellSignInput R)
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : NumberField.IsTotallyReal K → ∀ E,
      (-1 : ℝ) ^ actualFiveCorank E = (∏ᶠ v, bitSign (finiteRootBit R E v)) *
        ∏ _v : NumberField.InfinitePlace K, (-1 : ℝ)) :
    RankWithoutShaGoal (rootFamily R) := by
  apply relative_rank_direct_orbit (swan_positive_direct K) R (graph_vojta_of_manuscript hA)
    hR hP C hf hBW (five_local_point_direct K) hBrauer (kramer_of_sign_identity R hKT) hK
  intro ht E
  rw [root_sign_product]
  exact hGM ht E

end SelmerRank.HigherRecord
