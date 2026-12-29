import SelmerRank.PfaffianForbiddenRow
import SelmerRank.PfaffianForbiddenLine
import SelmerRank.PfaffianForbiddenSingular
import SelmerRank.PfaffianForbiddenRankOne

set_option autoImplicit false
noncomputable section

namespace SelmerRank
variable {F : Type} [Field F] [IsAlgClosed F] [Infinite F]

/-- The first twelve forbidden patterns in the actual coordinate table
are incompatible with the finite hyperplane sections and tangent
dimension of a smooth nondegenerate genus-one curve. -/
theorem pfaffian_forbidden_firstTwelve (A : AlternatingFive F)
    (h : PfaffianFiniteHyperplaneIntersections A) (hs : PfaffianTangentRegular A)
    (k : Fin 12) : ¬ PfaffianForbiddenPattern A (k.castLE (by decide)) := by
  intro hp
  fin_cases k
  · exact pfaffian_forbidden_1 A h hp
  · exact pfaffian_forbidden_2 A h hp
  · exact pfaffian_forbidden_3 A h hs hp
  · exact pfaffian_forbidden_4 A h hp
  · exact pfaffian_forbidden_5 A h hp
  · exact pfaffian_forbidden_6 A h hp
  · exact pfaffian_forbidden_7 A hs hp
  · exact pfaffian_forbidden_8 A h hp
  · exact pfaffian_forbidden_9 A hs hp
  · exact pfaffian_forbidden_10 A hs hp
  · exact pfaffian_forbidden_11 A hs hp
  · exact pfaffian_forbidden_12 A hs hp

end SelmerRank
