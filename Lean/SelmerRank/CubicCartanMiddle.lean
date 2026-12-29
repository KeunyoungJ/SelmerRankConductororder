import SelmerRank.CubicCartanSquare

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v

theorem cubic_disc_first_deep (a : Fin 10 → A) (m n : ℕ) (hm : m ≤ n+n)
    (h0 : a 0 ∈ localResidueIdeal v m) (h1 : a 1 ∈ localResidueIdeal v n)
    (h2 : a 2 ∈ localResidueIdeal v n) :
    ternaryCubicDiscriminant a ∈ localResidueIdeal v m := by
  let I := localResidueIdeal v m
  have hxy (x y : A) (hx : x ∈ localResidueIdeal v n) (hy : y ∈ localResidueIdeal v n) :
      Ideal.Quotient.mk I x * Ideal.Quotient.mk I y = 0 := by
    rw [←map_mul,Ideal.Quotient.eq_zero_iff_mem]
    apply localResidueIdeal_antitone' v hm
    apply localResidueIdeal_sq_le v n
    rw [pow_two]
    exact Ideal.mul_mem_mul hx hy
  rw [←Ideal.Quotient.eq_zero_iff_mem,ternaryCubicDiscriminant_map]
  apply cubic_disc_zero_first_square
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr h0
  · rw [pow_two]
    exact hxy _ _ h1 h1
  · exact hxy _ _ h1 h2
  · rw [pow_two]
    exact hxy _ _ h2 h2

/-- Twice the middle Cartan exponent is bounded by the raw discriminant
order. The assertion holds at the wild places as well. -/
theorem cubicCartan_middle_twice (f : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v)
    (hd : f.discriminant v ≠ 0) (k : Fin 3 → ℕ) (h0 : k 0 = 0) (h12 : k 1 ≤ k 2)
    (hg : (f.transform (localCartanDiagonal v k)).IsLocalIntegral v) :
    2*k 1 ≤ localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf)) := by
  let a := f.localIntegralCoeffs v hf
  have hne : ternaryCubicDiscriminant a ≠ 0 := by
    intro hz
    apply hd
    rw [← f.localIntegralDiscriminant_map v hf,hz,ZeroMemClass.coe_zero]
  have hdeep (i : Fin 10) (t : ℕ)
      (ht : (∑ j,k j*cubicCoefficientExponents i j)+t≤∑ j,k j) :
      a i∈localResidueIdeal v t := cubicCartan_coordinate_deep v f k hg i t ht
  apply ((localResidueIdeal_iff v _ _).mp _).resolve_left hne
  apply cubic_disc_first_deep v a (2*k 1) (k 1) (by omega)
  · exact hdeep 0 _ (by simp [cubicCoefficientExponents,Fin.sum_univ_three,h0];omega)
  · exact hdeep 1 _ (by simp [cubicCoefficientExponents,Fin.sum_univ_three,h0];omega)
  · exact hdeep 2 _ (by simp [cubicCoefficientExponents,Fin.sum_univ_three,h0];omega)

end SelmerRank
