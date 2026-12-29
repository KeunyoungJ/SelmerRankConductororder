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

theorem cubicDiscriminantA0_0_coeff_0 (a : Fin 10→R) :
  (8:R)*(cubicC4_0_a1_0 a)*(cubicC4_0_a1_0 a)*(cubicC4_0_a1_0 a) + (-8:R)*(cubicC6_0_a1_0 a)*(cubicC6_0_a1_0 a) + (-1:R)*(cubicLastRow_0_0_a1_0 a)*(cubicMinor_12345_0_a1_0 a) + (1:R)*(cubicLastRow_1_0_a1_0 a)*(cubicMinor_02345_0_a1_0 a) + (-1:R)*(cubicLastRow_2_0_a1_0 a)*(cubicMinor_01345_0_a1_0 a) + (1:R)*(cubicLastRow_3_0_a1_0 a)*(cubicMinor_01245_0_a1_0 a) + (-1:R)*(cubicLastRow_4_0_a1_0 a)*(cubicMinor_01235_0_a1_0 a) + (1:R)*(cubicLastRow_5_0_a1_0 a)*(cubicMinor_01234_0_a1_0 a) = 0 := by
  unfold cubicC4_0_a1_0 cubicC6_0_a1_0 cubicLastRow_0_0_a1_0 cubicLastRow_1_0_a1_0 cubicLastRow_2_0_a1_0 cubicLastRow_3_0_a1_0 cubicLastRow_4_0_a1_0 cubicLastRow_5_0_a1_0 cubicMinor_01234_0_a1_0 cubicMinor_01235_0_a1_0 cubicMinor_01245_0_a1_0 cubicMinor_01345_0_a1_0 cubicMinor_02345_0_a1_0 cubicMinor_12345_0_a1_0
  ring

theorem cubicDiscriminantA0_0_coeff_1 (a : Fin 10→R) :
  (24:R)*(cubicC4_0_a1_0 a)*(cubicC4_0_a1_0 a)*(cubicC4_0_a1_1 a) + (-16:R)*(cubicC6_0_a1_0 a)*(cubicC6_0_a1_1 a) + (-1:R)*(cubicLastRow_0_0_a1_0 a)*(cubicMinor_12345_0_a1_1 a) + (-1:R)*(cubicLastRow_0_0_a1_1 a)*(cubicMinor_12345_0_a1_0 a) + (1:R)*(cubicLastRow_1_0_a1_0 a)*(cubicMinor_02345_0_a1_1 a) + (1:R)*(cubicLastRow_1_0_a1_1 a)*(cubicMinor_02345_0_a1_0 a) + (-1:R)*(cubicLastRow_2_0_a1_0 a)*(cubicMinor_01345_0_a1_1 a) + (-1:R)*(cubicLastRow_2_0_a1_1 a)*(cubicMinor_01345_0_a1_0 a) + (1:R)*(cubicLastRow_3_0_a1_0 a)*(cubicMinor_01245_0_a1_1 a) + (1:R)*(cubicLastRow_3_0_a1_1 a)*(cubicMinor_01245_0_a1_0 a) + (-1:R)*(cubicLastRow_4_0_a1_0 a)*(cubicMinor_01235_0_a1_1 a) + (-1:R)*(cubicLastRow_4_0_a1_1 a)*(cubicMinor_01235_0_a1_0 a) + (1:R)*(cubicLastRow_5_0_a1_0 a)*(cubicMinor_01234_0_a1_1 a) = 0 := by
  unfold cubicC4_0_a1_0 cubicC4_0_a1_1 cubicC6_0_a1_0 cubicC6_0_a1_1 cubicLastRow_0_0_a1_0 cubicLastRow_0_0_a1_1 cubicLastRow_1_0_a1_0 cubicLastRow_1_0_a1_1 cubicLastRow_2_0_a1_0 cubicLastRow_2_0_a1_1 cubicLastRow_3_0_a1_0 cubicLastRow_3_0_a1_1 cubicLastRow_4_0_a1_0 cubicLastRow_4_0_a1_1 cubicLastRow_5_0_a1_0 cubicMinor_01234_0_a1_1 cubicMinor_01235_0_a1_0 cubicMinor_01235_0_a1_1 cubicMinor_01245_0_a1_0 cubicMinor_01245_0_a1_1 cubicMinor_01345_0_a1_0 cubicMinor_01345_0_a1_1 cubicMinor_02345_0_a1_0 cubicMinor_02345_0_a1_1 cubicMinor_12345_0_a1_0 cubicMinor_12345_0_a1_1
  ring

theorem cubicDiscriminantA0_0_coeff_2 (a : Fin 10→R) :
  (24:R)*(cubicC4_0_a1_0 a)*(cubicC4_0_a1_0 a)*(cubicC4_0_a1_2 a) + (24:R)*(cubicC4_0_a1_0 a)*(cubicC4_0_a1_1 a)*(cubicC4_0_a1_1 a) + (-16:R)*(cubicC6_0_a1_0 a)*(cubicC6_0_a1_2 a) + (-8:R)*(cubicC6_0_a1_1 a)*(cubicC6_0_a1_1 a) + (-1:R)*(cubicLastRow_0_0_a1_0 a)*(cubicMinor_12345_0_a1_2 a) + (-1:R)*(cubicLastRow_0_0_a1_1 a)*(cubicMinor_12345_0_a1_1 a) + (-1:R)*(cubicLastRow_0_0_a1_2 a)*(cubicMinor_12345_0_a1_0 a) + (1:R)*(cubicLastRow_1_0_a1_0 a)*(cubicMinor_02345_0_a1_2 a) + (1:R)*(cubicLastRow_1_0_a1_1 a)*(cubicMinor_02345_0_a1_1 a) + (-1:R)*(cubicLastRow_2_0_a1_0 a)*(cubicMinor_01345_0_a1_2 a) + (-1:R)*(cubicLastRow_2_0_a1_1 a)*(cubicMinor_01345_0_a1_1 a) + (1:R)*(cubicLastRow_3_0_a1_0 a)*(cubicMinor_01245_0_a1_2 a) + (1:R)*(cubicLastRow_3_0_a1_1 a)*(cubicMinor_01245_0_a1_1 a) + (-1:R)*(cubicLastRow_4_0_a1_0 a)*(cubicMinor_01235_0_a1_2 a) + (-1:R)*(cubicLastRow_4_0_a1_1 a)*(cubicMinor_01235_0_a1_1 a) + (1:R)*(cubicLastRow_5_0_a1_0 a)*(cubicMinor_01234_0_a1_2 a) = 0 := by
  unfold cubicC4_0_a1_0 cubicC4_0_a1_1 cubicC4_0_a1_2 cubicC6_0_a1_0 cubicC6_0_a1_1 cubicC6_0_a1_2 cubicLastRow_0_0_a1_0 cubicLastRow_0_0_a1_1 cubicLastRow_0_0_a1_2 cubicLastRow_1_0_a1_0 cubicLastRow_1_0_a1_1 cubicLastRow_2_0_a1_0 cubicLastRow_2_0_a1_1 cubicLastRow_3_0_a1_0 cubicLastRow_3_0_a1_1 cubicLastRow_4_0_a1_0 cubicLastRow_4_0_a1_1 cubicLastRow_5_0_a1_0 cubicMinor_01234_0_a1_2 cubicMinor_01235_0_a1_1 cubicMinor_01235_0_a1_2 cubicMinor_01245_0_a1_1 cubicMinor_01245_0_a1_2 cubicMinor_01345_0_a1_1 cubicMinor_01345_0_a1_2 cubicMinor_02345_0_a1_1 cubicMinor_02345_0_a1_2 cubicMinor_12345_0_a1_0 cubicMinor_12345_0_a1_1 cubicMinor_12345_0_a1_2
  ring

theorem cubicDiscriminantA0_0_coeff_3 (a : Fin 10→R) :
  (48:R)*(cubicC4_0_a1_0 a)*(cubicC4_0_a1_1 a)*(cubicC4_0_a1_2 a) + (8:R)*(cubicC4_0_a1_1 a)*(cubicC4_0_a1_1 a)*(cubicC4_0_a1_1 a) + (-16:R)*(cubicC6_0_a1_0 a)*(cubicC6_0_a1_3 a) + (-16:R)*(cubicC6_0_a1_1 a)*(cubicC6_0_a1_2 a) + (-1:R)*(cubicLastRow_0_0_a1_0 a)*(cubicMinor_12345_0_a1_3 a) + (-1:R)*(cubicLastRow_0_0_a1_1 a)*(cubicMinor_12345_0_a1_2 a) + (-1:R)*(cubicLastRow_0_0_a1_2 a)*(cubicMinor_12345_0_a1_1 a) + (1:R)*(cubicLastRow_1_0_a1_0 a)*(cubicMinor_02345_0_a1_3 a) + (1:R)*(cubicLastRow_1_0_a1_1 a)*(cubicMinor_02345_0_a1_2 a) + (-1:R)*(cubicLastRow_2_0_a1_0 a)*(cubicMinor_01345_0_a1_3 a) + (-1:R)*(cubicLastRow_2_0_a1_1 a)*(cubicMinor_01345_0_a1_2 a) + (1:R)*(cubicLastRow_3_0_a1_0 a)*(cubicMinor_01245_0_a1_3 a) + (1:R)*(cubicLastRow_3_0_a1_1 a)*(cubicMinor_01245_0_a1_2 a) + (-1:R)*(cubicLastRow_4_0_a1_0 a)*(cubicMinor_01235_0_a1_3 a) + (-1:R)*(cubicLastRow_4_0_a1_1 a)*(cubicMinor_01235_0_a1_2 a) + (1:R)*(cubicLastRow_5_0_a1_0 a)*(cubicMinor_01234_0_a1_3 a) = 0 := by
  unfold cubicC4_0_a1_0 cubicC4_0_a1_1 cubicC4_0_a1_2 cubicC6_0_a1_0 cubicC6_0_a1_1 cubicC6_0_a1_2 cubicC6_0_a1_3 cubicLastRow_0_0_a1_0 cubicLastRow_0_0_a1_1 cubicLastRow_0_0_a1_2 cubicLastRow_1_0_a1_0 cubicLastRow_1_0_a1_1 cubicLastRow_2_0_a1_0 cubicLastRow_2_0_a1_1 cubicLastRow_3_0_a1_0 cubicLastRow_3_0_a1_1 cubicLastRow_4_0_a1_0 cubicLastRow_4_0_a1_1 cubicLastRow_5_0_a1_0 cubicMinor_01234_0_a1_3 cubicMinor_01235_0_a1_2 cubicMinor_01235_0_a1_3 cubicMinor_01245_0_a1_2 cubicMinor_01245_0_a1_3 cubicMinor_01345_0_a1_2 cubicMinor_01345_0_a1_3 cubicMinor_02345_0_a1_2 cubicMinor_02345_0_a1_3 cubicMinor_12345_0_a1_1 cubicMinor_12345_0_a1_2 cubicMinor_12345_0_a1_3
  ring

theorem cubicDiscriminantA0_0_coeff_4 (a : Fin 10→R) :
  (24:R)*(cubicC4_0_a1_0 a)*(cubicC4_0_a1_2 a)*(cubicC4_0_a1_2 a) + (24:R)*(cubicC4_0_a1_1 a)*(cubicC4_0_a1_1 a)*(cubicC4_0_a1_2 a) + (-16:R)*(cubicC6_0_a1_1 a)*(cubicC6_0_a1_3 a) + (-8:R)*(cubicC6_0_a1_2 a)*(cubicC6_0_a1_2 a) + (-1:R)*(cubicLastRow_0_0_a1_0 a)*(cubicMinor_12345_0_a1_4 a) + (-1:R)*(cubicLastRow_0_0_a1_1 a)*(cubicMinor_12345_0_a1_3 a) + (-1:R)*(cubicLastRow_0_0_a1_2 a)*(cubicMinor_12345_0_a1_2 a) + (1:R)*(cubicLastRow_1_0_a1_0 a)*(cubicMinor_02345_0_a1_4 a) + (1:R)*(cubicLastRow_1_0_a1_1 a)*(cubicMinor_02345_0_a1_3 a) + (-1:R)*(cubicLastRow_2_0_a1_0 a)*(cubicMinor_01345_0_a1_4 a) + (-1:R)*(cubicLastRow_2_0_a1_1 a)*(cubicMinor_01345_0_a1_3 a) + (1:R)*(cubicLastRow_3_0_a1_0 a)*(cubicMinor_01245_0_a1_4 a) + (1:R)*(cubicLastRow_3_0_a1_1 a)*(cubicMinor_01245_0_a1_3 a) + (-1:R)*(cubicLastRow_4_0_a1_0 a)*(cubicMinor_01235_0_a1_4 a) + (-1:R)*(cubicLastRow_4_0_a1_1 a)*(cubicMinor_01235_0_a1_3 a) + (1:R)*(cubicLastRow_5_0_a1_0 a)*(cubicMinor_01234_0_a1_4 a) = 0 := by
  unfold cubicC4_0_a1_0 cubicC4_0_a1_1 cubicC4_0_a1_2 cubicC6_0_a1_1 cubicC6_0_a1_2 cubicC6_0_a1_3 cubicLastRow_0_0_a1_0 cubicLastRow_0_0_a1_1 cubicLastRow_0_0_a1_2 cubicLastRow_1_0_a1_0 cubicLastRow_1_0_a1_1 cubicLastRow_2_0_a1_0 cubicLastRow_2_0_a1_1 cubicLastRow_3_0_a1_0 cubicLastRow_3_0_a1_1 cubicLastRow_4_0_a1_0 cubicLastRow_4_0_a1_1 cubicLastRow_5_0_a1_0 cubicMinor_01234_0_a1_4 cubicMinor_01235_0_a1_3 cubicMinor_01235_0_a1_4 cubicMinor_01245_0_a1_3 cubicMinor_01245_0_a1_4 cubicMinor_01345_0_a1_3 cubicMinor_01345_0_a1_4 cubicMinor_02345_0_a1_3 cubicMinor_02345_0_a1_4 cubicMinor_12345_0_a1_2 cubicMinor_12345_0_a1_3 cubicMinor_12345_0_a1_4
  ring

theorem cubicDiscriminantA0_0_coeff_5 (a : Fin 10→R) :
  (24:R)*(cubicC4_0_a1_1 a)*(cubicC4_0_a1_2 a)*(cubicC4_0_a1_2 a) + (-16:R)*(cubicC6_0_a1_2 a)*(cubicC6_0_a1_3 a) + (-1:R)*(cubicLastRow_0_0_a1_1 a)*(cubicMinor_12345_0_a1_4 a) + (-1:R)*(cubicLastRow_0_0_a1_2 a)*(cubicMinor_12345_0_a1_3 a) + (1:R)*(cubicLastRow_1_0_a1_1 a)*(cubicMinor_02345_0_a1_4 a) + (-1:R)*(cubicLastRow_2_0_a1_1 a)*(cubicMinor_01345_0_a1_4 a) + (1:R)*(cubicLastRow_3_0_a1_0 a)*(cubicMinor_01245_0_a1_5 a) + (1:R)*(cubicLastRow_3_0_a1_1 a)*(cubicMinor_01245_0_a1_4 a) + (-1:R)*(cubicLastRow_4_0_a1_0 a)*(cubicMinor_01235_0_a1_5 a) + (-1:R)*(cubicLastRow_4_0_a1_1 a)*(cubicMinor_01235_0_a1_4 a) + (1:R)*(cubicLastRow_5_0_a1_0 a)*(cubicMinor_01234_0_a1_5 a) = 0 := by
  unfold cubicC4_0_a1_1 cubicC4_0_a1_2 cubicC6_0_a1_2 cubicC6_0_a1_3 cubicLastRow_0_0_a1_1 cubicLastRow_0_0_a1_2 cubicLastRow_1_0_a1_1 cubicLastRow_2_0_a1_1 cubicLastRow_3_0_a1_0 cubicLastRow_3_0_a1_1 cubicLastRow_4_0_a1_0 cubicLastRow_4_0_a1_1 cubicLastRow_5_0_a1_0 cubicMinor_01234_0_a1_5 cubicMinor_01235_0_a1_4 cubicMinor_01235_0_a1_5 cubicMinor_01245_0_a1_4 cubicMinor_01245_0_a1_5 cubicMinor_01345_0_a1_4 cubicMinor_02345_0_a1_4 cubicMinor_12345_0_a1_3 cubicMinor_12345_0_a1_4
  ring

theorem cubicDiscriminantA0_0_coeff_6 (a : Fin 10→R) :
  (8:R)*(cubicC4_0_a1_2 a)*(cubicC4_0_a1_2 a)*(cubicC4_0_a1_2 a) + (-8:R)*(cubicC6_0_a1_3 a)*(cubicC6_0_a1_3 a) + (-1:R)*(cubicLastRow_0_0_a1_2 a)*(cubicMinor_12345_0_a1_4 a) + (1:R)*(cubicLastRow_3_0_a1_1 a)*(cubicMinor_01245_0_a1_5 a) + (-1:R)*(cubicLastRow_4_0_a1_1 a)*(cubicMinor_01235_0_a1_5 a) = 0 := by
  unfold cubicC4_0_a1_2 cubicC6_0_a1_3 cubicLastRow_0_0_a1_2 cubicLastRow_3_0_a1_1 cubicLastRow_4_0_a1_1 cubicMinor_01235_0_a1_5 cubicMinor_01245_0_a1_5 cubicMinor_12345_0_a1_4
  ring

theorem cubicDiscriminant_coeff_0 (a : Fin 10→R) :
  (-1:R)*(cubicLastRow_0_0 a)*(cubicMinor_12345_0 a) + (1:R)*(cubicLastRow_1_0 a)*(cubicMinor_02345_0 a) + (-1:R)*(cubicLastRow_2_0 a)*(cubicMinor_01345_0 a) + (1:R)*(cubicLastRow_3_0 a)*(cubicMinor_01245_0 a) + (-1:R)*(cubicLastRow_4_0 a)*(cubicMinor_01235_0 a) + (1:R)*(cubicLastRow_5_0 a)*(cubicMinor_01234_0 a) + (8:R)*(cubicC4_0 a)*(cubicC4_0 a)*(cubicC4_0 a) + (-8:R)*(cubicC6_0 a)*(cubicC6_0 a) = 0 := by
  rw [cubicC4_0_a1_decomp,cubicC6_0_a1_decomp,cubicLastRow_0_0_a1_decomp,cubicLastRow_1_0_a1_decomp,cubicLastRow_2_0_a1_decomp,cubicLastRow_3_0_a1_decomp,cubicLastRow_4_0_a1_decomp,cubicLastRow_5_0_a1_decomp,cubicMinor_01234_0_a1_decomp,cubicMinor_01235_0_a1_decomp,cubicMinor_01245_0_a1_decomp,cubicMinor_01345_0_a1_decomp,cubicMinor_02345_0_a1_decomp,cubicMinor_12345_0_a1_decomp]
  have hcoeff0 := cubicDiscriminantA0_0_coeff_0 a
  have hcoeff1 := cubicDiscriminantA0_0_coeff_1 a
  have hcoeff2 := cubicDiscriminantA0_0_coeff_2 a
  have hcoeff3 := cubicDiscriminantA0_0_coeff_3 a
  have hcoeff4 := cubicDiscriminantA0_0_coeff_4 a
  have hcoeff5 := cubicDiscriminantA0_0_coeff_5 a
  have hcoeff6 := cubicDiscriminantA0_0_coeff_6 a
  generalize cubicC4_0_a1_0 a = z0, cubicC4_0_a1_1 a = z1, cubicC4_0_a1_2 a = z2, cubicC6_0_a1_0 a = z3, cubicC6_0_a1_1 a = z4, cubicC6_0_a1_2 a = z5, cubicC6_0_a1_3 a = z6, cubicLastRow_0_0_a1_0 a = z7, cubicLastRow_0_0_a1_1 a = z8, cubicLastRow_0_0_a1_2 a = z9, cubicLastRow_1_0_a1_0 a = z10, cubicLastRow_1_0_a1_1 a = z11, cubicLastRow_2_0_a1_0 a = z12, cubicLastRow_2_0_a1_1 a = z13, cubicLastRow_3_0_a1_0 a = z14, cubicLastRow_3_0_a1_1 a = z15, cubicLastRow_4_0_a1_0 a = z16, cubicLastRow_4_0_a1_1 a = z17, cubicLastRow_5_0_a1_0 a = z18, cubicMinor_01234_0_a1_0 a = z19, cubicMinor_01234_0_a1_1 a = z20, cubicMinor_01234_0_a1_2 a = z21, cubicMinor_01234_0_a1_3 a = z22, cubicMinor_01234_0_a1_4 a = z23, cubicMinor_01234_0_a1_5 a = z24, cubicMinor_01235_0_a1_0 a = z25, cubicMinor_01235_0_a1_1 a = z26, cubicMinor_01235_0_a1_2 a = z27, cubicMinor_01235_0_a1_3 a = z28, cubicMinor_01235_0_a1_4 a = z29, cubicMinor_01235_0_a1_5 a = z30, cubicMinor_01245_0_a1_0 a = z31, cubicMinor_01245_0_a1_1 a = z32, cubicMinor_01245_0_a1_2 a = z33, cubicMinor_01245_0_a1_3 a = z34, cubicMinor_01245_0_a1_4 a = z35, cubicMinor_01245_0_a1_5 a = z36, cubicMinor_01345_0_a1_0 a = z37, cubicMinor_01345_0_a1_1 a = z38, cubicMinor_01345_0_a1_2 a = z39, cubicMinor_01345_0_a1_3 a = z40, cubicMinor_01345_0_a1_4 a = z41, cubicMinor_02345_0_a1_0 a = z42, cubicMinor_02345_0_a1_1 a = z43, cubicMinor_02345_0_a1_2 a = z44, cubicMinor_02345_0_a1_3 a = z45, cubicMinor_02345_0_a1_4 a = z46, cubicMinor_12345_0_a1_0 a = z47, cubicMinor_12345_0_a1_1 a = z48, cubicMinor_12345_0_a1_2 a = z49, cubicMinor_12345_0_a1_3 a = z50, cubicMinor_12345_0_a1_4 a = z51 at hcoeff0 hcoeff1 hcoeff2 hcoeff3 hcoeff4 hcoeff5 hcoeff6 ⊢
  linear_combination (a 1)^0 * hcoeff0 + (a 1)^1 * hcoeff1 + (a 1)^2 * hcoeff2 + (a 1)^3 * hcoeff3 + (a 1)^4 * hcoeff4 + (a 1)^5 * hcoeff5 + (a 1)^6 * hcoeff6

end SelmerRank
