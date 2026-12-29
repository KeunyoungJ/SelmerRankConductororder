import SelmerRank.PrimitiveModel

set_option autoImplicit false
noncomputable section
open IsDedekindDomain HeightOneSpectrum WeierstrassCurve
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem localValuation_lt_one_iff (v : FinitePrime K) (x : LocalField v) :
    localValuation v x < 1 ↔
      (IsDiscreteValuationRing.maximalIdeal (LocalIntegers v)).valuation (LocalField v) x < 1 := by
  rw [lt_iff_le_and_ne,lt_iff_le_and_ne,localValuation_le_one_iff]
  exact and_congr_right (fun _ => not_congr (localValuation_eq_one_iff v x))

theorem coeffOrder_tame_c4_c6 (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) :
    coeffOrder v (-48:K) = 0 ∧ coeffOrder v (-864:K) = 0 := by
  obtain ⟨h2,h3⟩ := coeffOrder_two_three v hv
  rw [coeffOrder_neg,show (48:K) = 2^4*3 by norm_num, coeffOrder_mul v (by norm_num) (by norm_num),
    coeffOrder_pow v (by norm_num),h2,h3]
  rw [coeffOrder_neg,show (864:K) = 2^5*3^3 by norm_num, coeffOrder_mul v (by norm_num) (by norm_num),
    coeffOrder_pow v (by norm_num), coeffOrder_pow v (by norm_num),h2,h3]
  norm_num

theorem local_c4_exp (v : FinitePrime K) (p : Pair K) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (ha : p.val.1 ≠ 0) :
    localValuation v ((shortCurve p)⁄(LocalField v)).c₄ = WithZero.exp (-coeffOrder v p.val.1) := by
  rw [show ((shortCurve p)⁄(LocalField v)).c₄ =
      (algebraMap K (LocalField v)) ((shortCurve p).c₄) from map_c₄ _ _,
    c₄_of_isShortNF,shortCurve]
  rw [localValuation_algebraMap_exp v (mul_ne_zero (by norm_num) ha),
    coeffOrder_mul v (by norm_num) ha, (coeffOrder_tame_c4_c6 v hv).1,zero_add]

theorem local_c6_exp (v : FinitePrime K) (p : Pair K) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (hb : p.val.2 ≠ 0) :
    localValuation v ((shortCurve p)⁄(LocalField v)).c₆ = WithZero.exp (-coeffOrder v p.val.2) := by
  rw [show ((shortCurve p)⁄(LocalField v)).c₆ =
      (algebraMap K (LocalField v)) ((shortCurve p).c₆) from map_c₆ _ _,
    c₆_of_isShortNF,shortCurve]
  rw [localValuation_algebraMap_exp v (mul_ne_zero (by norm_num) hb),
    coeffOrder_mul v (by norm_num) hb, (coeffOrder_tame_c4_c6 v hv).2,zero_add]

theorem local_c4_zero (v : FinitePrime K) (p : Pair K) (ha : p.val.1 = 0) :
    ((shortCurve p)⁄(LocalField v)).c₄ = 0 := by
  rw [show ((shortCurve p)⁄(LocalField v)).c₄ =
      (algebraMap K (LocalField v)) ((shortCurve p).c₄) from map_c₄ _ _,
    c₄_of_isShortNF]
  simp [shortCurve,ha]

/-- An integral admissible change from a primitive short equation away
from six cannot lower the discriminant valuation. -/
theorem tame_integral_scale (v : FinitePrime K) (p : Pair K)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (hp : contentOrder v p = 0)
    (C : VariableChange (LocalField v))
    (hC : IsIntegral (LocalIntegers v) (C • ((shortCurve p)⁄(LocalField v)))) :
    localValuation v (C.u⁻¹ : (LocalField v)ˣ) ≤ 1 := by
  let M := (shortCurve p)⁄(LocalField v)
  let := hC
  have h₄ : localValuation v (C • M).c₄ ≤ 1 := by
    rw [← integralModel_c₄_eq (LocalIntegers v) (C • M)]
    exact (adicCompletionIntegers.integers K v).map_le_one _
  have h₆ : localValuation v (C • M).c₆ ≤ 1 := by
    rw [← integralModel_c₆_eq (LocalIntegers v) (C • M)]
    exact (adicCompletionIntegers.integers K v).map_le_one _
  obtain ⟨_,_,hprim⟩ := primitive_pair_orders v p hp
  let k : ℤ := (localValuation v (C.u⁻¹ : (LocalField v)ˣ)).log
  have hk : localValuation v (C.u⁻¹ : (LocalField v)ˣ) = WithZero.exp k :=
    (WithZero.exp_log ((localValuation v).ne_zero_iff.mpr C.u⁻¹.ne_zero)).symm
  rw [hk,← WithZero.exp_zero,WithZero.exp_le_exp]
  by_contra! hpos
  change 0 < k at hpos
  rcases hprim with ⟨ha,ha'⟩|⟨hb,hb'⟩
  · rw [variableChange_c₄,map_mul,map_pow,hk,show M = (shortCurve p)⁄(LocalField v) from rfl,
      local_c4_exp v p hv ha,← WithZero.exp_nsmul,← WithZero.exp_add,
      ← WithZero.exp_zero,WithZero.exp_le_exp] at h₄
    rw [nsmul_eq_mul] at h₄
    norm_num at h₄
    omega
  · rw [variableChange_c₆,map_mul,map_pow,hk,show M = (shortCurve p)⁄(LocalField v) from rfl,
      local_c6_exp v p hv hb,← WithZero.exp_nsmul,← WithZero.exp_add,
      ← WithZero.exp_zero,WithZero.exp_le_exp] at h₆
    rw [nsmul_eq_mul] at h₆
    norm_num at h₆
    omega

theorem tame_primitive_isMinimal (v : FinitePrime K) (p : Pair K)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (hp : contentOrder v p = 0) :
    IsMinimal (LocalIntegers v) ((shortCurve p)⁄(LocalField v)) := by
  let M := (shortCurve p)⁄(LocalField v)
  let hi := localShortCurve_integral v p hp
  let := hi
  refine ⟨⟨by simpa only [one_smul] using hi,?_⟩⟩
  intro C hC _
  let := hC
  change (valuation_Δ_aux (LocalIntegers v) (C • M)).val ≤
    (valuation_Δ_aux (LocalIntegers v) (1 • M)).val
  simp only [one_smul,valuation_Δ_aux_eq_of_isIntegral,variableChange_Δ,map_mul,map_pow]
  have hh := (localValuation_le_one_iff v (C.u⁻¹ : (LocalField v)ˣ)).mp
    (tame_integral_scale v p hv hp C hC)
  exact mul_le_of_le_one_left' (pow_le_one₀ zero_le hh)

theorem local_disc_exp (v : FinitePrime K) (p : Pair K) :
    localValuation v ((shortCurve p)⁄(LocalField v)).Δ =
      WithZero.exp (-ordPrime K v (shortCurve p).Δ') := by
  rw [show ((shortCurve p)⁄(LocalField v)).Δ =
      (algebraMap K (LocalField v)) (shortCurve p).Δ from map_Δ _ _,
    localValuation_algebraMap_exp v (show (shortCurve p).Δ ≠ 0 from (shortCurve p).Δ'.ne_zero)]
  change WithZero.exp (-coeffOrder v ((shortCurve p).Δ' : K)) = _
  rw [coeffOrder_unit]

theorem primitiveDisc_nonneg (v : FinitePrime K) (E : IsoClass K) :
    0 ≤ primitiveDisc v E := by
  obtain ⟨p,hp,hprim⟩ := primitive_pair_exists v E
  let M := (shortCurve p)⁄(LocalField v)
  let := localShortCurve_integral v p hprim
  have h : localValuation v M.Δ ≤ 1 := by
    rw [← integralModel_Δ_eq (LocalIntegers v) M]
    exact (adicCompletionIntegers.integers K v).map_le_one _
  rw [show M = (shortCurve p)⁄(LocalField v) from rfl,local_disc_exp,
    ← WithZero.exp_zero,WithZero.exp_le_exp] at h
  rw [← hp]
  change 0 ≤ ordPrime K v (shortCurve p).Δ' - 12*contentOrder v p
  omega

/-- On any primitive tame short pair, the three Mathlib reduction types
coincide with the exponent rule. -/
theorem tame_reduction_classification (v : FinitePrime K) (p : Pair K)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (hp : contentOrder v p = 0) :
    let M := (shortCurve p)⁄(LocalField v)
    let E : IsoClass K := Quotient.mk (scale K 2) p
    (HasGoodReduction (LocalIntegers v) M ↔ tameFormula v E = 0) ∧
    (HasMultiplicativeReduction (LocalIntegers v) M ↔ tameFormula v E = 1) ∧
    (HasAdditiveReduction (LocalIntegers v) M ↔ tameFormula v E = 2) := by
  dsimp only
  let M := (shortCurve p)⁄(LocalField v)
  let E : IsoClass K := Quotient.mk (scale K 2) p
  have hm := tame_primitive_isMinimal v p hv hp
  have hdisc : localValuation v M.Δ = WithZero.exp (-primitiveDisc v E) := by
    rw [show M = (shortCurve p)⁄(LocalField v) from rfl,local_disc_exp]
    change _ = WithZero.exp (-(ordPrime K v (shortCurve p).Δ' - 12*contentOrder v p))
    rw [hp,mul_zero,sub_zero]
  have hn := primitiveDisc_nonneg v E
  have hr : primitiveMin v E = weightedOrder v p := by
    change weightedOrder v p % 12 = weightedOrder v p
    obtain ⟨h₁,h₂⟩ := primitive_pair_weightedOrder v p hp
    omega
  have hΔeq : localValuation v M.Δ = 1 ↔ primitiveDisc v E = 0 := by
    rw [hdisc,← WithZero.exp_zero,WithZero.exp_injective.eq_iff]
    omega
  have hΔlt : localValuation v M.Δ < 1 ↔ 0 < primitiveDisc v E := by
    rw [hdisc,← WithZero.exp_zero,WithZero.exp_lt_exp]
    omega
  obtain ⟨ha,hb,_⟩ := primitive_pair_orders v p hp
  have hA : localValuation v ((shortCurve p)⁄(LocalField v)).c₄ = 1 ↔
      p.val.1 ≠ 0 ∧ coeffOrder v p.val.1 = 0 := by
    by_cases ha' : p.val.1 = 0
    · simp [local_c4_zero v p ha', ha']
    · rw [local_c4_exp v p hv ha',← WithZero.exp_zero,WithZero.exp_injective.eq_iff]
      simp [ha']
  have hAlt : localValuation v ((shortCurve p)⁄(LocalField v)).c₄ < 1 ↔
      p.val.1 = 0 ∨ 0 < coeffOrder v p.val.1 := by
    by_cases ha' : p.val.1 = 0
    · simp [local_c4_zero v p ha', ha']
    · rw [local_c4_exp v p hv ha',← WithZero.exp_zero,WithZero.exp_lt_exp]
      simp [ha']
  -- A nonunit c₄ and unit B give unit discriminant. If both short
  -- coefficients are nonunits, their discriminant is a nonunit.
  have hbad : 0 < primitiveDisc v E →
      (p.val.1 ≠ 0 ∧ coeffOrder v p.val.1 = 0 ↔ primitiveMin v E = 0) := by
    intro hD
    have h := primitive_pair_weightedOrder v p hp
    rw [hr]
    by_cases hA0 : p.val.1 = 0
    · have hB0 : p.val.2 ≠ 0 := fun hb' => p.property (by simp [hA0,hb'])
      have hδ : primitiveDisc v E = 2*coeffOrder v p.val.2 := by
        change ordPrime K v (shortCurve p).Δ' - 12*contentOrder v p = _
        rw [hp,mul_zero,sub_zero,← coeffOrder_unit,show ((shortCurve p).Δ':K) = (shortCurve p).Δ from rfl,
          shortCurve_discriminant,hA0,zero_pow (by decide),mul_zero,zero_add,
          coeffOrder_mul v (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero _ hB0)),
          (coeffOrder_tame_constants v hv).2.2,coeffOrder_mul v (by norm_num) (pow_ne_zero _ hB0),
          (coeffOrder_tame_constants v hv).2.1,coeffOrder_pow v hB0]
        omega
      simp [weightedOrder,hA0]
      omega
    · by_cases hB0 : p.val.2 = 0
      · simp [weightedOrder,hA0,hB0]
      · simp only [weightedOrder,ite_eq_right hA0,ite_eq_right hB0]
        have hnot : ¬ (0 < coeffOrder v p.val.1 ∧ coeffOrder v p.val.2 = 0) := by
          rintro ⟨hapos,hb0⟩
          have h4 := coeffOrder_pow v hA0 3
          have h27 := coeffOrder_pow v hB0 2
          have hsum : coeffOrder v (4*p.val.1^3+27*p.val.2^2) = 0 := by
            have hconst4 : coeffOrder v (4:K) = 0 := by
              rw [show (4:K)=2^2 by norm_num,coeffOrder_pow v (by norm_num),
                (coeffOrder_two_three v hv).1]; norm_num
            have hval₁ : v.valuation K (4*p.val.1^3) < 1 := by
              rw [valuation_eq_exp_coeffOrder v (mul_ne_zero (by norm_num) (pow_ne_zero _ hA0)),
                coeffOrder_mul v (by norm_num) (pow_ne_zero _ hA0),hconst4,h4,
                ← WithZero.exp_zero,WithZero.exp_lt_exp]
              omega
            have hval₂ : v.valuation K (27*p.val.2^2) = 1 := by
              rw [valuation_eq_exp_coeffOrder v (mul_ne_zero (by norm_num) (pow_ne_zero _ hB0)),
                coeffOrder_mul v (by norm_num) (pow_ne_zero _ hB0),
                (coeffOrder_tame_constants v hv).2.1,h27,hb0]
              norm_num [WithZero.exp_zero]
            have hs : v.valuation K (4*p.val.1^3+27*p.val.2^2) = 1 := by
              apply le_antisymm
              · exact (Valuation.map_add _ _ _).trans (by rw [hval₂,max_eq_right hval₁.le])
              · by_contra! hlt
                have hsub := Valuation.map_sub (v.valuation K) (4*p.val.1^3+27*p.val.2^2) (4*p.val.1^3)
                rw [add_sub_cancel_left] at hsub
                rw [hval₂] at hsub
                exact (not_lt_of_ge hsub) (max_lt_iff.mpr ⟨hlt,hval₁⟩)
            rw [valuation_eq_exp_coeffOrder v p.property,← WithZero.exp_zero,WithZero.exp_injective.eq_iff] at hs
            omega
          have hD' : primitiveDisc v E = 0 := by
            change ordPrime K v (shortCurve p).Δ' - 12*contentOrder v p = _
            rw [hp,mul_zero,sub_zero,← coeffOrder_unit,
              show ((shortCurve p).Δ':K) = (shortCurve p).Δ from rfl,
              shortCurve_discriminant,coeffOrder_mul v (by norm_num) p.property,
              (coeffOrder_tame_constants v hv).2.2,hsum]
            ring
          omega
        constructor
        · intro h
          omega
        · intro h
          exact ⟨hA0,by omega⟩
  have hgood : primitiveDisc v E = 0 → primitiveMin v E = 0 := by
    intro hD
    by_contra hmin
    have hA : p.val.1 = 0 ∨ 0 < coeffOrder v p.val.1 := by
      by_cases ha' : p.val.1 = 0
      · exact Or.inl ha'
      · right
        by_cases hb' : p.val.2 = 0
        · rw [hr,weightedOrder,ite_eq_right ha',ite_eq_left hb'] at hmin
          omega
        · rw [hr,weightedOrder,ite_eq_right ha',ite_eq_right hb'] at hmin
          omega
    have hB : p.val.2 = 0 ∨ 0 < coeffOrder v p.val.2 := by
      by_cases hb' : p.val.2 = 0
      · exact Or.inl hb'
      · right
        by_cases ha' : p.val.1 = 0
        · rw [hr,weightedOrder,ite_eq_left ha'] at hmin
          omega
        · rw [hr,weightedOrder,ite_eq_right ha',ite_eq_right hb'] at hmin
          omega
    have hconst4 : coeffOrder v (4:K) = 0 := by
      rw [show (4:K)=2^2 by norm_num,coeffOrder_pow v (by norm_num),
        (coeffOrder_two_three v hv).1]; norm_num
    have h1 : v.valuation K (4*p.val.1^3) < 1 := by
      rcases hA with hA|hA
      · simp [hA]
      · have hA' : p.val.1 ≠ 0 := fun hz => by simp [hz,coeffOrder] at hA
        rw [valuation_eq_exp_coeffOrder v (mul_ne_zero (by norm_num) (pow_ne_zero _ hA')),
          coeffOrder_mul v (by norm_num) (pow_ne_zero _ hA'),hconst4,
          coeffOrder_pow v hA',← WithZero.exp_zero,WithZero.exp_lt_exp]
        omega
    have h2 : v.valuation K (27*p.val.2^2) < 1 := by
      rcases hB with hB|hB
      · simp [hB]
      · have hB' : p.val.2 ≠ 0 := fun hz => by simp [hz,coeffOrder] at hB
        rw [valuation_eq_exp_coeffOrder v (mul_ne_zero (by norm_num) (pow_ne_zero _ hB')),
          coeffOrder_mul v (by norm_num) (pow_ne_zero _ hB'),(coeffOrder_tame_constants v hv).2.1,
          coeffOrder_pow v hB',← WithZero.exp_zero,WithZero.exp_lt_exp]
        omega
    have hh := (Valuation.map_add (v.valuation K) (4*p.val.1^3) (27*p.val.2^2)).trans_lt
      (max_lt_iff.mpr ⟨h1,h2⟩)
    have hh' : v.valuation K (shortCurve p).Δ < 1 := by
      rw [shortCurve_discriminant,map_mul,valuation_eq_exp_coeffOrder v (by norm_num : (-16:K) ≠ 0),
        (coeffOrder_tame_constants v hv).2.2,neg_zero,WithZero.exp_zero,one_mul]
      exact hh
    have hd' : ordPrime K v (shortCurve p).Δ' = 0 := by
      change ordPrime K v (shortCurve p).Δ' - 12*contentOrder v p = 0 at hD
      omega
    rw [show (shortCurve p).Δ = ((shortCurve p).Δ':K) from rfl,
      valuation_eq_exp_coeffOrder v (shortCurve p).Δ'.ne_zero,coeffOrder_unit,hd',
      neg_zero,WithZero.exp_zero] at hh'
    exact (lt_irrefl _ hh')
  change (HasGoodReduction (LocalIntegers v) M ↔ _) ∧
    (HasMultiplicativeReduction (LocalIntegers v) M ↔ _) ∧
    (HasAdditiveReduction (LocalIntegers v) M ↔ _)
  rw [hasGoodReduction_iff,hasMultiplicativeReduction_iff,hasAdditiveReduction_iff,
    and_iff_right hm,and_iff_right hm,and_iff_right hm,
    ← localValuation_eq_one_iff,← localValuation_lt_one_iff,← localValuation_eq_one_iff,hΔeq,hΔlt]
  rw [← localValuation_lt_one_iff v M.c₄]
  change (_ ↔ tameFormula v E = 0) ∧ (_ ↔ tameFormula v E = 1) ∧ (_ ↔ tameFormula v E = 2)
  unfold tameFormula
  by_cases hr0 : primitiveMin v E = 0
  · rw [ite_eq_left hr0]
    by_cases hD : primitiveDisc v E = 0
    · simp [hD]
    · have hDpos : 0 < primitiveDisc v E := by omega
      have hA0 := (hbad hDpos).mpr hr0
      have hAeq : localValuation v M.c₄ = 1 := hA.mpr hA0
      simp [hD,hDpos,hAeq]
  · have hDpos : 0 < primitiveDisc v E := by
      by_contra! h
      exact hr0 (hgood (by omega))
    have hAnot : ¬ (p.val.1 ≠ 0 ∧ coeffOrder v p.val.1 = 0) :=
      fun h => hr0 ((hbad hDpos).mp h)
    have hA' : p.val.1 = 0 ∨ 0 < coeffOrder v p.val.1 := by
      by_cases h : p.val.1 = 0
      · exact Or.inl h
      · exact Or.inr (by have hn' : coeffOrder v p.val.1 ≠ 0 := fun hz => hAnot ⟨h,hz⟩; omega)
    have hAlt' : localValuation v M.c₄ < 1 := hAlt.mpr hA'
    simp [hr0,hDpos,hDpos.ne',hAlt',hAlt'.ne]

end SelmerRank
