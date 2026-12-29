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

theorem cubicDiscriminantA0_3_coeff_0 (a : Fin 10→R) :
  (8:R)*(cubicC4_1_a1_0 a)*(cubicC4_1_a1_0 a)*(cubicC4_1_a1_0 a) + (-16:R)*(cubicC6_1_a1_0 a)*(cubicC6_2_a1_0 a) + (-1:R)*(cubicLastRow_0_1_a1_0 a)*(cubicMinor_12345_2_a1_0 a) + (1:R)*(cubicLastRow_1_0_a1_0 a)*(cubicMinor_02345_3_a1_0 a) + (1:R)*(cubicLastRow_1_1_a1_0 a)*(cubicMinor_02345_2_a1_0 a) + (-1:R)*(cubicLastRow_2_0_a1_0 a)*(cubicMinor_01345_3_a1_0 a) + (-1:R)*(cubicLastRow_2_1_a1_0 a)*(cubicMinor_01345_2_a1_0 a) + (1:R)*(cubicLastRow_3_0_a1_0 a)*(cubicMinor_01245_3_a1_0 a) + (-1:R)*(cubicLastRow_4_0_a1_0 a)*(cubicMinor_01235_3_a1_0 a) + (1:R)*(cubicLastRow_5_0_a1_0 a)*(cubicMinor_01234_3_a1_0 a) = 0 := by
  unfold cubicC4_1_a1_0 cubicC6_1_a1_0 cubicC6_2_a1_0 cubicLastRow_0_1_a1_0 cubicLastRow_1_0_a1_0 cubicLastRow_1_1_a1_0 cubicLastRow_2_0_a1_0 cubicLastRow_2_1_a1_0 cubicLastRow_3_0_a1_0 cubicLastRow_4_0_a1_0 cubicLastRow_5_0_a1_0 cubicMinor_01234_3_a1_0 cubicMinor_01235_3_a1_0 cubicMinor_01245_3_a1_0 cubicMinor_01345_2_a1_0 cubicMinor_01345_3_a1_0 cubicMinor_02345_2_a1_0 cubicMinor_02345_3_a1_0 cubicMinor_12345_2_a1_0
  ring

theorem cubicDiscriminantA0_3_coeff_1 (a : Fin 10→R) :
  (-16:R)*(cubicC6_1_a1_1 a)*(cubicC6_2_a1_0 a) + (-1:R)*(cubicLastRow_0_1_a1_0 a)*(cubicMinor_12345_2_a1_1 a) + (1:R)*(cubicLastRow_1_0_a1_1 a)*(cubicMinor_02345_3_a1_0 a) + (1:R)*(cubicLastRow_1_1_a1_0 a)*(cubicMinor_02345_2_a1_1 a) + (-1:R)*(cubicLastRow_2_0_a1_1 a)*(cubicMinor_01345_3_a1_0 a) + (-1:R)*(cubicLastRow_2_1_a1_0 a)*(cubicMinor_01345_2_a1_1 a) + (1:R)*(cubicLastRow_3_0_a1_1 a)*(cubicMinor_01245_3_a1_0 a) + (-1:R)*(cubicLastRow_4_0_a1_1 a)*(cubicMinor_01235_3_a1_0 a) = 0 := by
  unfold cubicC6_1_a1_1 cubicC6_2_a1_0 cubicLastRow_0_1_a1_0 cubicLastRow_1_0_a1_1 cubicLastRow_1_1_a1_0 cubicLastRow_2_0_a1_1 cubicLastRow_2_1_a1_0 cubicLastRow_3_0_a1_1 cubicLastRow_4_0_a1_1 cubicMinor_01235_3_a1_0 cubicMinor_01245_3_a1_0 cubicMinor_01345_2_a1_1 cubicMinor_01345_3_a1_0 cubicMinor_02345_2_a1_1 cubicMinor_02345_3_a1_0 cubicMinor_12345_2_a1_1
  ring

theorem cubicDiscriminant_coeff_3 (a : Fin 10→R) :
  (-1:R)*(cubicLastRow_0_1 a)*(cubicMinor_12345_2 a) + (1:R)*(cubicLastRow_1_0 a)*(cubicMinor_02345_3 a) + (1:R)*(cubicLastRow_1_1 a)*(cubicMinor_02345_2 a) + (-1:R)*(cubicLastRow_2_0 a)*(cubicMinor_01345_3 a) + (-1:R)*(cubicLastRow_2_1 a)*(cubicMinor_01345_2 a) + (1:R)*(cubicLastRow_3_0 a)*(cubicMinor_01245_3 a) + (-1:R)*(cubicLastRow_4_0 a)*(cubicMinor_01235_3 a) + (1:R)*(cubicLastRow_5_0 a)*(cubicMinor_01234_3 a) + (8:R)*(cubicC4_1 a)*(cubicC4_1 a)*(cubicC4_1 a) + (-8:R)*(cubicC6_1 a)*(cubicC6_2 a) + (-8:R)*(cubicC6_2 a)*(cubicC6_1 a) = 0 := by
  rw [cubicC4_1_a1_decomp,cubicC6_1_a1_decomp,cubicC6_2_a1_decomp,cubicLastRow_0_1_a1_decomp,cubicLastRow_1_0_a1_decomp,cubicLastRow_1_1_a1_decomp,cubicLastRow_2_0_a1_decomp,cubicLastRow_2_1_a1_decomp,cubicLastRow_3_0_a1_decomp,cubicLastRow_4_0_a1_decomp,cubicLastRow_5_0_a1_decomp,cubicMinor_01234_3_a1_decomp,cubicMinor_01235_3_a1_decomp,cubicMinor_01245_3_a1_decomp,cubicMinor_01345_2_a1_decomp,cubicMinor_01345_3_a1_decomp,cubicMinor_02345_2_a1_decomp,cubicMinor_02345_3_a1_decomp,cubicMinor_12345_2_a1_decomp]
  have hcoeff0 := cubicDiscriminantA0_3_coeff_0 a
  have hcoeff1 := cubicDiscriminantA0_3_coeff_1 a
  generalize cubicC4_1_a1_0 a = z0, cubicC6_1_a1_0 a = z1, cubicC6_1_a1_1 a = z2, cubicC6_2_a1_0 a = z3, cubicLastRow_0_1_a1_0 a = z4, cubicLastRow_1_0_a1_0 a = z5, cubicLastRow_1_0_a1_1 a = z6, cubicLastRow_1_1_a1_0 a = z7, cubicLastRow_2_0_a1_0 a = z8, cubicLastRow_2_0_a1_1 a = z9, cubicLastRow_2_1_a1_0 a = z10, cubicLastRow_3_0_a1_0 a = z11, cubicLastRow_3_0_a1_1 a = z12, cubicLastRow_4_0_a1_0 a = z13, cubicLastRow_4_0_a1_1 a = z14, cubicLastRow_5_0_a1_0 a = z15, cubicMinor_01234_3_a1_0 a = z16, cubicMinor_01235_3_a1_0 a = z17, cubicMinor_01245_3_a1_0 a = z18, cubicMinor_01345_2_a1_0 a = z19, cubicMinor_01345_2_a1_1 a = z20, cubicMinor_01345_3_a1_0 a = z21, cubicMinor_02345_2_a1_0 a = z22, cubicMinor_02345_2_a1_1 a = z23, cubicMinor_02345_3_a1_0 a = z24, cubicMinor_12345_2_a1_0 a = z25, cubicMinor_12345_2_a1_1 a = z26 at hcoeff0 hcoeff1 ⊢
  linear_combination (a 1)^0 * hcoeff0 + (a 1)^1 * hcoeff1

end SelmerRank
