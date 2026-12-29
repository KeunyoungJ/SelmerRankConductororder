import SelmerRank.OrbitConductor
import SelmerRankManuscript.Atlas
import SelmerRankManuscript.SAVFiniteness

/-! Selmer averages and rank bounds from the closed-point inequality.

Both theorems use OpenAI/math `TruncatedBound.lean` and the geometric
statements cited in `Atlas` at commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
The other common inputs are Freitas–Siksek, Lemma 4.3 (`hP`),
Alpöge–Anonymous, `CountsFiveExponentials` (`hf`), Barroero–Widmer, Theorem 1.3
(`hBW`), and Csahók–Kutas–Montessinos–Zábrádi, Theorems 2.4 and 2.6
(`hBrauer`). The rank theorem also uses the Sha inputs in `SAVFiniteness`. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry OAI.NumberTheory.Vojta.Geometry
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open QuarticPoint

variable {K : Type} [Field K] [NumberField K]

/-- Selmer averages with actual conductor data and an arbitrary
unused sign function. -/
theorem selmer_mean_by_conductor
    (h : ClosedPointTruncatedBound)
    (facts : ∀ (X : Scheme.{0}) [IsIntegral X], SourceFacts X)
    (hP : WildPotentialInput (local_conductor_complete K))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (negative : IsoClass K → Bool)
    (hBrauer : BrauerRestrictionInput K) :
    MeanGoal ((actualConductorData (local_conductor_complete K)).family negative) :=
  mean_orbit_conductor (absolute_of_closed_point h facts) hP C hf hBW negative hBrauer

/-- Rank bounds with Sha finiteness. For the arithmetic specialization take `R.bit v W`
to be the bit of the actual local root number, with sign
`(-1) ^ (R.bit v W).val` for every nonsingular model. Use this same `R`
in `hR`, `hKT` and `hpar`. The good and archimedean signs come from
Cowland Kellock–Dokchitser, Theorem 2.3, and the unramified twist rule
from Plymen, (9)–(10). The bad-place stability, Kramer–Tunnell identity
and absolute parity are from Dokchitser–Dokchitser, Proposition 3.3 and
Theorems 1.5, 4.7 and 1.2, respectively.

The rank proof obtains the two-primary and three-primary Sha finiteness
conditions over the two-division field from Silverman's cubic model
(`hgeom`) and OpenAI/math `ShaAV/Finiteness.lean`, `SAV.main` (`hfin`). -/
theorem rank_bounds_with_sha_finiteness
    (R : LocalRootNumberInput (local_conductor_complete K))
    (h : ClosedPointTruncatedBound)
    (facts : ∀ (X : Scheme.{0}) [IsIntegral X], SourceFacts X)
    (hR : LocalBadSignStability R)
    (hP : WildPotentialInput (local_conductor_complete K))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (hBrauer : BrauerRestrictionInput K)
    (hKT : KramerTunnellSignInput R)
    (hgeom : SilvermanWeierstrassModel)
    (hfin : SAV.Theorem1_2)
    (hpar : ∀ E, ShaPrimaryOnTwoDivisionField_actualMultiplication E →
      (-1 : ℝ) ^ classRank K E = (∏ᶠ v, bitSign (finiteRootBit R E v)) *
        ∏ _v : NumberField.InfinitePlace K, (-1 : ℝ)) :
    RankGoal (rootFamily R) :=
  rank_orbit_conductor R (absolute_of_closed_point h facts) hR hP C hf hBW hBrauer
    hKT (point_sha_finiteness_of_sav hgeom hfin) hpar

end SelmerRank.HigherRecord
