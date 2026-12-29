import SelmerRankManuscript.ManuscriptGoals
import SelmerRankManuscript.ShortFromVojta

/-! Selmer averages and rank bounds by conductor.

* Selmer averages: `SelmerRank.HigherRecord.selmer_mean_by_conductor`.
* Rank bounds with Sha finiteness: `SelmerRank.HigherRecord.rank_bounds_with_sha_finiteness`.
* Rank bounds without Sha finiteness: `SelmerRank.HigherRecord.relative_rank_orbit_conductor` under
  `ManuscriptVojta`, or `short_rank_from_closed_point` using the closed-point bound.

The external statement modules and the bridges are compiled by
`scripts/verify.py` in the same Lean environment as SelmerRank. -/
