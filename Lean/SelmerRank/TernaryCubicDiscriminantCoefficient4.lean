import SelmerRank.TernaryCubicDiscriminantCoefficientData
import SelmerRank.TernaryCubicDiscriminantSecond01234
import SelmerRank.TernaryCubicDiscriminantSecond01235
import SelmerRank.TernaryCubicDiscriminantSecond01245
import SelmerRank.TernaryCubicDiscriminantSecond01345
import SelmerRank.TernaryCubicDiscriminantSecond02345
import SelmerRank.TernaryCubicDiscriminantSecond12345
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

theorem cubicDiscriminantA0_4_coeff_0 (a : Fin 10→R) :
  (-8:R)*(cubicC6_2_a1_0 a)*(cubicC6_2_a1_0 a) + (1:R)*(cubicLastRow_1_1_a1_0 a)*(cubicMinor_02345_3_a1_0 a) + (-1:R)*(cubicLastRow_2_1_a1_0 a)*(cubicMinor_01345_3_a1_0 a) = 0 := by
  unfold cubicC6_2_a1_0 cubicLastRow_1_1_a1_0 cubicLastRow_2_1_a1_0 cubicMinor_01345_3_a1_0 cubicMinor_02345_3_a1_0
  ring

theorem cubicDiscriminant_coeff_4 (a : Fin 10→R) :
  (1:R)*(cubicLastRow_1_1 a)*(cubicMinor_02345_3 a) + (-1:R)*(cubicLastRow_2_1 a)*(cubicMinor_01345_3 a) + (-8:R)*(cubicC6_2 a)*(cubicC6_2 a) = 0 := by
  rw [cubicC6_2_a1_decomp,cubicLastRow_1_1_a1_decomp,cubicLastRow_2_1_a1_decomp,cubicMinor_01345_3_a1_decomp,cubicMinor_02345_3_a1_decomp]
  have hcoeff0 := cubicDiscriminantA0_4_coeff_0 a
  generalize cubicC6_2_a1_0 a = z0, cubicLastRow_1_1_a1_0 a = z1, cubicLastRow_2_1_a1_0 a = z2, cubicMinor_01345_3_a1_0 a = z3, cubicMinor_02345_3_a1_0 a = z4 at hcoeff0 ⊢
  linear_combination (a 1)^0 * hcoeff0

end SelmerRank
