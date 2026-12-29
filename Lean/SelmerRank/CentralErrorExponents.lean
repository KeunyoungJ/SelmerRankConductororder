import SelmerRank.ArchLatticeError

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def sieveEta (K : Type) [Field K] [NumberField K] : ℝ := latticeSaving K/64

theorem sieveEta_pos : 0 < sieveEta K := div_pos latticeSaving_pos (by norm_num)

theorem sieveEta_le : sieveEta K ≤ 1/192 := by
  unfold sieveEta
  have h := latticeSaving_le (K := K)
  linarith

theorem sieveGamma_lt_quarter {γ : ℝ} (hγ : γ ≤ sieveEta K/16) : γ < 1/4 := by
  have h := sieveEta_le (K := K)
  linarith

theorem central_error_exponents {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ sieveEta K/16) :
    (1+γ)*(5/6-3*sieveEta K/8) ≤ 5/6-γ/24 ∧
      (1+γ)*(5/6-latticeSaving K+16*sieveEta K) ≤ 5/6-γ/24 ∧
      (1+γ)*(5/6-sieveEta K/2) ≤ 5/6-γ/24 ∧
      (1+γ)*(5/6-(11/12:ℝ))+11/12 ≤ 5/6-γ/24 := by
  have ha := sieveEta_pos (K := K)
  have he : latticeSaving K = 64*sieveEta K := by unfold sieveEta; ring
  have hga : 0 ≤ γ*sieveEta K := mul_nonneg hγ.le ha.le
  rw [he]
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

theorem central_error_terms {γ X : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ sieveEta K/16) (hX : 1 ≤ X) :
    let Z := X^(1+γ)
    let Y := Z^(sieveEta K)
    (Z^(1+sieveEta K/8-1/6)/Y^(1/2:ℝ) ≤ X^(5/6-γ/24)) ∧
      (Z^(5/6-latticeSaving K)*Y^16 ≤ X^(5/6-γ/24)) ∧
      (Z^(5/6:ℝ)/Y^(1/2:ℝ) ≤ X^(5/6-γ/24)) ∧
      (Z^(5/6-(11/12:ℝ))*X^(11/12:ℝ) ≤ X^(5/6-γ/24)) := by
  dsimp
  have hX0 := zero_lt_one.trans_le hX
  have hZ0 : 0 < X^(1+γ) := Real.rpow_pos_of_pos hX0 _
  obtain ⟨h1,h2,h3,h4⟩ := central_error_exponents (K:=K) hγ hγ'
  constructor
  · rw [← Real.rpow_mul hZ0.le,← Real.rpow_sub hZ0,← Real.rpow_mul hX0.le]
    apply Real.rpow_le_rpow_of_exponent_le hX
    convert h1 using 1
    ring
  constructor
  · rw [← Real.rpow_mul_natCast hZ0.le,← Real.rpow_add hZ0,← Real.rpow_mul hX0.le]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le hX (by simpa only [mul_comm (sieveEta K) 16] using h2)
  constructor
  · rw [← Real.rpow_mul hZ0.le,← Real.rpow_sub hZ0,← Real.rpow_mul hX0.le]
    apply Real.rpow_le_rpow_of_exponent_le hX
    convert h3 using 1
    ring
  · rw [← Real.rpow_mul hX0.le,← Real.rpow_add hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX h4

end SelmerRank
