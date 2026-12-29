import SelmerRank.QuadricSquarefreeWitness

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
open Polynomial Matrix
open scoped Classical

namespace SelmerRank

/-- Integer certificate for the simple-root witness modulo 101. -/
def quadricSquarefreeBezoutU : ℤ[X] :=
  (41)*X^22+
  (41)*X^21+
  (14)*X^20+
  (-17)*X^19+
  (49)*X^18+
  (36)*X^17+
  (-42)*X^16+
  (6)*X^15+
  (28)*X^14+
  (5)*X^13+
  (34)*X^12+
  (31)*X^11+
  (-46)*X^10+
  (-48)*X^9+
  (48)*X^8+
  (26)*X^7+
  (-10)*X^6+
  (48)*X^5+
  (-13)*X^4+
  (-2)*X^3+
  (-39)*X^2+
  (25)*X^1+
  (23)*X^0

def quadricSquarefreeBezoutV : ℤ[X] :=
  (-48)*X^23+
  (-31)*X^22+
  (2)*X^21+
  (-37)*X^20+
  (35)*X^19+
  (-39)*X^18+
  (4)*X^17+
  (-36)*X^16+
  (-26)*X^15+
  (7)*X^14+
  (-29)*X^13+
  (19)*X^12+
  (-46)*X^11+
  (19)*X^10+
  (-3)*X^9+
  (21)*X^8+
  (-4)*X^7+
  (25)*X^6+
  (19)*X^5+
  (12)*X^4+
  (6)*X^3+
  (-4)*X^2+
  (-40)*X^1+
  (18)*X^0

def quadricSquarefreeBezoutW : ℤ[X] :=
  (-717527973888)*X^46+
  (-6175089229824)*X^45+
  (-32656582508544)*X^44+
  (-134788354670592)*X^43+
  (-452800014188544)*X^42+
  (-1284692162641920)*X^41+
  (-3157244032057344)*X^40+
  (-6780789291220992)*X^39+
  (-12830485071790080)*X^38+
  (-21546455462313984)*X^37+
  (-32190028968886272)*X^36+
  (-43005376135692288)*X^35+
  (-52065583742582784)*X^34+
  (-58224098257403904)*X^33+
  (-61827076193255424)*X^32+
  (-64253624888328192)*X^31+
  (-65602610547130368)*X^30+
  (-64656170312269824)*X^29+
  (-62135936653197312)*X^28+
  (-60124388653006848)*X^27+
  (-58615040474873856)*X^26+
  (-56320855306665984)*X^25+
  (-51800762920992768)*X^24+
  (-42653133771374592)*X^23+
  (-28133427492421632)*X^22+
  (-11204784568664064)*X^21+
  (4535954555535360)*X^20+
  (17635319645995008)*X^19+
  (28287315046563840)*X^18+
  (36327071038832640)*X^17+
  (39606809870204928)*X^16+
  (35663906227617792)*X^15+
  (26197278364532736)*X^14+
  (16188636483551232)*X^13+
  (7863580678422528)*X^12+
  (806995649101824)*X^11+
  (-4177611391500288)*X^10+
  (-5876374271164416)*X^9+
  (-4401553502896128)*X^8+
  (-1227750610305024)*X^7+
  (891889083482112)*X^6+
  (606812592144384)*X^5+
  (-212700386820096)*X^4+
  (-97136255434752)*X^3+
  (175631279063040)*X^2+
  (100975754870784)*X^1+
  (10462604119699)*X^0

theorem quadricSquarefreeBezout_identity :
    let P := quadricDiscriminantLine (quadricSquarefreeBase ℤ)
    quadricSquarefreeBezoutU*P+quadricSquarefreeBezoutV*P.derivative =
      1+101*quadricSquarefreeBezoutW := by
  dsimp only
  rw [quadricSquarefreeBase_discriminant]
  unfold quadricSquarefreeBezoutU quadricSquarefreeBezoutV quadricSquarefreeBezoutW
  simp [quadricSquarefreeResolvent,BinaryQuartic.discInvariant,BinaryQuartic.I,BinaryQuartic.J,
    Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.derivative_pow]
  ring

end SelmerRank
