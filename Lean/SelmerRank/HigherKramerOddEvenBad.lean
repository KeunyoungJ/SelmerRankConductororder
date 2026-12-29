import SelmerRank.HigherPotentialThree
import SelmerRank.HigherKramerOddUnramifiedBit

/-! When the derivative and pair discriminant have equal order and the separation is at least as deep, a nonzero small conductor is additive. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddEvenBadChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_even_bad (hC : LocalConductorInput K)
    (hv : residueCharacteristic v = 3)
    (p : LocalIntegers v × LocalIntegers v) (hd : (localEquation v p).Δ ≠ 0)
    (hf : localConductorExponent v hC (localEquation v p) = 1 ∨
      localConductorExponent v hC (localEquation v p) = 2)
    (r : F) (hr : r^3+(p.1:F)*r+(p.2:F) = 0)
    (hclose : w (3*r)^2 ≤ w (-3*r^2-4*(p.1:F)))
    (hc' : w (3*r^2+(p.1:F)) = w (-3*r^2-4*(p.1:F))) :
    localConductorExponent v hC (localEquation v p) = 2 := by
  let D := -3*r^2-4*(p.1:F)
  let C := 3*r^2+(p.1:F)
  let W := localEquation v p
  have h₄ := potential_three_four v hv
  have h₃ : w (3:F) ≤ 1 := by
    rw [←map_ofNat (algebraMap K F) 3]
    exact localValuation_algebraMap_le_one v _ (by
      have h := globalInteger_coeffOrder_nonneg v (3:𝓞 K)
      rw [map_ofNat] at h
      exact h)
  have hΔ : W.Δ = (4*C)^2*D := by
    rw [show W = localEquation v p from rfl,localEquation_disc,localDiscriminant]
    change -(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2) = _
    rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr]
    unfold C D
    ring
  have hΔ₁ : w W.Δ = (w C)^2*w D := by rw [hΔ,map_mul,map_pow,map_mul,h₄,one_mul]
  have h₁ : w W.c₄ = w (4*(3*r)^2+12*D) := by
    congr 1
    simp [W,localEquation,c₄,b₂,b₄,D]
    ring
  have h₂ : w (12:F) ≤ 1 := by rw [show (12:F)=4*3 by ring,map_mul,h₄,one_mul]; exact h₃
  have h : w ((3*r)^2) ≤ w D := by rw [map_pow]; exact hclose
  have hC' : w C = w D := hc'
  have h₇ : w W.c₄ ≤ w D := by
    rw [h₁]
    apply ((w).map_add _ _).trans
    rw [map_mul,map_mul,h₄,one_mul]
    exact max_le h (mul_le_of_le_one_left zero_le h₂)
  apply hf.resolve_left
  intro hf'
  have ht : 1 < w (W.c₄^3/W.Δ) := by
    obtain ⟨V,hm⟩ := W.exists_isMinimal (LocalIntegers v)
    let := hm
    have hg := (localConductorExponent_spec v hC W hd).1.2 V hm
    rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
      (W := V • W) (LocalIntegers v) with hGood|hMult|hAdd
    · exact (Nat.one_ne_zero (hf'.symm.trans (hg.1 hGood))).elim
    · have hne : (V • W).Δ ≠ 0 := by
        rw [variableChange_Δ]
        exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hd
      rw [←(local_potential_change v W V).1,map_div₀,map_pow,
        (localValuation_eq_one_iff v _).mpr hMult.multiplicativeReduction,one_pow,
        lt_div_iff₀ ((w).pos_iff.mpr hne),one_mul]
      exact (localValuation_lt_one_iff v _).mpr hMult.badReduction
    · obtain ⟨s,_,hs⟩ := hg.2.2 hAdd
      change localConductorExponent v hC W = 1 at hf'
      omega
  rw [map_div₀,map_pow,lt_div_iff₀ ((w).pos_iff.mpr hd),one_mul,hΔ₁,hC',←pow_succ] at ht
  exact ht.not_ge (pow_le_pow_left₀ zero_le h₇ _)

end SelmerRank.HigherRecord
