import SelmerRank.HigherKramerRootTwist
import SelmerRank.HigherPotentialConductor

/-! Twisting a good equation by a uniformizer at a tame place
gives conductor exponent two. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v

theorem kramer_twist_exponent (hC : LocalConductorInput K) (hv : 5 ≤ residueCharacteristic v)
    (W : WeierstrassCurve F) (h₄ : w W.c₄ < 1) (hΔ : w W.Δ = WithZero.exp (-6)) :
    localConductorExponent v hC W = 2 := by
  have hW : W.Δ ≠ 0 := (w).ne_zero_iff.mp (hΔ ▸ WithZero.exp_ne_zero)
  obtain ⟨C,hmin⟩ := W.exists_isMinimal A
  let := hmin
  have hd : w (C • W).Δ ≤ 1 := local_integral_discriminant v _ inferInstance
  rw [variableChange_Δ,map_mul,map_pow,hΔ,←WithZero.exp_log ((w).ne_zero_iff.mpr (Units.ne_zero _)),
    ←WithZero.exp_nsmul,←WithZero.exp_add,←WithZero.exp_zero,WithZero.exp_le_exp,nsmul_eq_mul] at hd
  have hu : w C.u⁻¹.val ≤ 1 := by
    rw [←WithZero.exp_log ((w).ne_zero_iff.mpr (Units.ne_zero _)),←WithZero.exp_zero,WithZero.exp_le_exp]
    omega
  have h₁ : w (C • W).Δ < 1 := by
    rw [variableChange_Δ,map_mul,map_pow,hΔ]
    refine (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hu)).trans_lt ?_
    rw [←WithZero.exp_zero,WithZero.exp_lt_exp]
    norm_num
  have h₂ : w (C • W).c₄ < 1 := by
    rw [variableChange_c₄,map_mul,map_pow]
    exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hu)).trans_lt h₄
  have hg := (localConductorExponent_spec v hC W hW).1.2 C hmin
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
      (W:=C • W) A with g|m|a
  · exact (h₁.ne ((localValuation_eq_one_iff v _).mpr g.goodReduction)).elim
  · exact (h₂.ne ((localValuation_eq_one_iff v _).mpr m.multiplicativeReduction)).elim
  · obtain ⟨s,hs,he⟩ := hg.2.2 a
    rw [he,hs.unique v (hC.tameSwanZero v hv W hW)]

theorem kramer_uniformizer_exponent (hC : LocalConductorInput K) (hv : 5 ≤ residueCharacteristic v)
    (p : A × A) (hg : w (localEquation v p).Δ = 1) :
    localConductorExponent v hC (localTwistEquation v (globalUniformizer v) p) = 2 := by
  let d := finiteUnitsMap v (globalUniformizer v)
  let W := localShortTwist (p.1:F) (p.2:F) d
  have hu : w d.val = WithZero.exp (-1) := by
    simpa [d] using hilbert_uniformizer_value v 1
  change localConductorExponent v hC W = 2
  apply kramer_twist_exponent v hC hv
  · have h : W.c₄ = d.val^2 * (localEquation v p).c₄ := by
      simp [W,localShortTwist,localShort,localEquation,WeierstrassCurve.c₄,
        WeierstrassCurve.b₂,WeierstrassCurve.b₄]
      ring
    have h₄ : w (localEquation v p).c₄ ≤ 1 := by
      let := localEquation_integral v p
      rw [←integralModel_c₄_eq A (localEquation v p)]
      exact (adicCompletionIntegers.integers K v).map_le_one _
    rw [h,map_mul,map_pow,hu]
    refine (mul_le_of_le_one_right zero_le h₄).trans_lt ?_
    rw [←WithZero.exp_nsmul,←WithZero.exp_zero,WithZero.exp_lt_exp]
    norm_num
  · have h : W.Δ = d.val^6 * (localEquation v p).Δ := by
      simp [W,localShortTwist,localShort,localEquation,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
        WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
      ring
    rw [h,map_mul,map_pow,hu,hg,mul_one,←WithZero.exp_nsmul]
    norm_num

end SelmerRank.HigherRecord

