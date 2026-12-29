import SelmerRank.AllSections
import SelmerRank.OrbitConductor
import SelmerRankManuscript.Atlas

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry OAI.NumberTheory.Vojta.Geometry
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open QuarticPoint

variable {K : Type} [Field K] [NumberField K]

/-- Rank bounds without Sha finiteness. The closed-point bound of OpenAI/math
`TruncatedBound.lean` and the geometric inputs cited in `Atlas` supply
the section inequality through `manuscript_vojta_of_absolute`. The other
common inputs are Freitas–Siksek, Lemma 4.3 (`hP`), Alpöge–Anonymous,
`CountsFiveExponentials` (`hf`), Barroero–Widmer, Theorem 1.3 (`hBW`), and
Csahók–Kutas–Montessinos–Zábrádi, Theorems 2.4 and 2.6 (`hBrauer`).

For the arithmetic specialization take `R.bit v W` to be the bit of the
actual local root number, with sign `(-1) ^ (R.bit v W).val` for every
nonsingular model. Use this same `R` in `hR`, `hKT` and `hGM`. The good
and archimedean signs come from Cowland Kellock–Dokchitser, Theorem 2.3,
and the unramified twist rule from Plymen, (9)–(10). Dokchitser–Dokchitser,
Proposition 3.3 and Theorems 1.5, 4.7 and 4.3 give `hR`, `hKT` and `hK`.
Green–Maistret, Theorem 1.5 and Corollary 6.6, give `hGM` at 5 over totally
real fields. -/
theorem short_rank_from_closed_point
    (R : LocalRootNumberInput (local_conductor_complete K))
    (h : ClosedPointTruncatedBound)
    (facts : ∀ (X : Scheme.{0}) [IsIntegral X], SourceFacts X)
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
    RankWithoutShaGoal (rootFamily R) :=
  relative_rank_orbit_conductor R (manuscript_vojta_of_absolute (absolute_of_closed_point h facts))
    hR hP C hf hBW hBrauer hKT hK hGM

end SelmerRank.HigherRecord
