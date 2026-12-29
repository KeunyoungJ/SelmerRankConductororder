import SelmerRank.LocalSwan

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def localClassCurve (v : FinitePrime K) (E : IsoClass K) : WeierstrassCurve (LocalField v) :=
  (shortCurve E.out)⁄(LocalField v)

theorem localClassCurve_disc_ne_zero (v : FinitePrime K) (E : IsoClass K) :
    (localClassCurve v E).Δ ≠ 0 := by
  change ((shortCurve E.out).map (algebraMap K (LocalField v))).Δ ≠ 0
  rw [map_Δ]
  exact (map_ne_zero_iff _ (algebraMap K (LocalField v)).injective).mpr (shortCurve E.out).Δ'.ne_zero

theorem localClassCurve_change (v : FinitePrime K) {E : IsoClass K} {p : Pair K}
    (hp : Quotient.mk (scale K 2) p = E) :
    ∃ C : VariableChange (LocalField v), C • localClassCurve v E = (shortCurve p)⁄(LocalField v) := by
  obtain ⟨C,hC⟩ := (short_equiv_iff _ _).mpr (Quotient.exact ((Quotient.out_eq E).trans hp.symm))
  refine ⟨C.map (algebraMap K (LocalField v)),?_⟩
  change C.map _ • (shortCurve E.out).map _ = (shortCurve p).map _
  rw [map_variableChange,hC]

theorem tame_localConductor_eq (h : LocalConductorInput K) (v : FinitePrime K) (E : IsoClass K)
    (hv : (6:𝓞 K) ∉ v.asIdeal) :
    localConductorExponent v h (localClassCurve v E) = tameFormula v E := by
  obtain ⟨p,hp,hprim⟩ := primitive_pair_exists v E
  obtain ⟨C,hC⟩ := localClassCurve_change v hp
  have hf := (localConductorExponent_spec v h _ (localClassCurve_disc_ne_zero v E)).1
  have hmin := tame_primitive_isMinimal v p hv hprim
  have h' := hf.2 C (hC.symm ▸ hmin)
  obtain ⟨hg,hm,ha⟩ := tame_reduction_classification v p hv hprim
  rw [hp] at hg hm ha
  rw [hC] at h'
  by_cases h0 : tameFormula v E = 0
  · exact (h'.1 (hg.mpr h0)).trans h0.symm
  · by_cases h1 : tameFormula v E = 1
    · exact (h'.2.1 (hm.mpr h1)).trans h1.symm
    · have h2 : tameFormula v E = 2 := by
        unfold tameFormula at *
        split at h0 <;> split at h1 <;> split <;> simp_all
      obtain ⟨s,hs,heq⟩ := h'.2.2 (ha.mpr h2)
      have hz := h.tameSwanZero v (residueCharacteristic_tame v hv)
        (localClassCurve v E) (localClassCurve_disc_ne_zero v E)
      rw [IsLocalSwan.unique v hs hz,add_zero] at heq
      exact heq.trans h2.symm

def actualConductorData (h : LocalConductorInput K) : WildExponents K where
  f := fun E v => localConductorExponent v h (localClassCurve v E)
  bound := localConductorBound
  le_bound := fun E v _ =>
    (localConductorExponent_spec v h _ (localClassCurve_disc_ne_zero v E)).2

theorem actualConductor_exponent_eq (h : LocalConductorInput K) (E : IsoClass K) (v : FinitePrime K) :
    (actualConductorData h).exponent E v =
      localConductorExponent v h (localClassCurve v E) := by
  by_cases hv : (6:𝓞 K) ∈ v.asIdeal
  · simp [WildExponents.exponent,actualConductorData,hv]
  · simp [WildExponents.exponent,hv,tame_localConductor_eq h v E hv]

theorem goodAt_of_actualConductor_zero (h : LocalConductorInput K) (E : IsoClass K) (v : FinitePrime K)
    (hz : (actualConductorData h).exponent E v = 0) : GoodAt v (shortCurve E.out) := by
  rw [actualConductor_exponent_eq] at hz
  let M := localClassCurve v E
  change localConductorExponent v h M = 0 at hz
  have he := (localConductorExponent_spec v h M (localClassCurve_disc_ne_zero v E)).1
  obtain ⟨C,hC⟩ := M.exists_isMinimal (LocalIntegers v)
  have hf := he.2 C hC
  let := hC
  refine ⟨C,?_⟩
  change (C • M).HasGoodReduction (LocalIntegers v)
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
    (W := C • M) (LocalIntegers v) with hg|hm|ha
  · exact hg
  · have hh := hf.2.1 hm
    omega
  · obtain ⟨s,_,hh⟩ := hf.2.2 ha
    omega

theorem completionOrder_algebraMap (v : FinitePrime K) {x : K} (hx : x ≠ 0) :
    completionOrder v (algebraMap K (LocalField v) x) = coeffOrder v x := by
  rw [completionOrder,localValuation_algebraMap_exp v hx,WithZero.log_exp,neg_neg]

theorem completionOrder_le_iff (v : FinitePrime K) {x y : LocalField v}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    completionOrder v x ≤ completionOrder v y ↔
      (IsDedekindDomain.HeightOneSpectrum.valuation (LocalField v)
        (IsDiscreteValuationRing.maximalIdeal (LocalIntegers v))) y ≤
      (IsDedekindDomain.HeightOneSpectrum.valuation (LocalField v)
        (IsDiscreteValuationRing.maximalIdeal (LocalIntegers v))) x := by
  let w := (IsDiscreteValuationRing.maximalIdeal (LocalIntegers v)).valuation (LocalField v)
  have h := localValuation_le_one_iff v (y/x)
  rw [map_div₀,map_div₀,
    div_le_one₀ (zero_lt_iff.mpr ((localValuation v).ne_zero_iff.mpr hx)),
    div_le_one₀ (zero_lt_iff.mpr (w.ne_zero_iff.mpr hx))] at h
  change completionOrder v x ≤ completionOrder v y ↔ w y ≤ w x
  rw [← h, ← WithZero.exp_log ((localValuation v).ne_zero_iff.mpr hx),
    ← WithZero.exp_log ((localValuation v).ne_zero_iff.mpr hy),
    WithZero.exp_le_exp,completionOrder,completionOrder]
  omega

theorem actualConductor_le_primitiveDisc (h : LocalConductorInput K) (E : IsoClass K) (v : FinitePrime K) :
    ((actualConductorData h).exponent E v : ℤ) ≤ primitiveDisc v E := by
  obtain ⟨p,hp,hprim⟩ := primitive_pair_exists v E
  obtain ⟨D,hD⟩ := localClassCurve_change v hp
  let W := localClassCurve v E
  obtain ⟨C,hC⟩ := W.exists_isMinimal (LocalIntegers v)
  let := hC
  have hd : IsIntegral (LocalIntegers v) ((D*C⁻¹) • (C • W)) := by
    rw [mul_smul,inv_smul_smul]
    rw [show W = localClassCurve v E from rfl,hD]
    exact localShortCurve_integral v p hprim
  have hh := hC.val_Δ_maximal.le hd
  rw [mul_smul,inv_smul_smul,one_smul] at hh
  let hDint : IsIntegral (LocalIntegers v) (D • W) := by
    rw [show W = localClassCurve v E from rfl,hD]
    exact localShortCurve_integral v p hprim
  let := hDint
  change (valuation_Δ_aux (LocalIntegers v) (D • W)).val ≤
    (valuation_Δ_aux (LocalIntegers v) (C • W)).val at hh
  rw [valuation_Δ_aux_eq_of_isIntegral,valuation_Δ_aux_eq_of_isIntegral] at hh
  have hn : W.Δ ≠ 0 := localClassCurve_disc_ne_zero v E
  have hnC : (C • W).Δ ≠ 0 := by rw [variableChange_Δ]; exact mul_ne_zero (pow_ne_zero _ C.u⁻¹.ne_zero) hn
  have hnD : (D • W).Δ ≠ 0 := by rw [variableChange_Δ]; exact mul_ne_zero (pow_ne_zero _ D.u⁻¹.ne_zero) hn
  have hcompare := (completionOrder_le_iff v hnC hnD).mpr hh
  have hbound := h.oggBound v W _ (localConductorExponent_spec v h W hn).1 C hC
  rw [actualConductor_exponent_eq]
  refine hbound.trans (hcompare.trans_eq ?_)
  rw [show W = localClassCurve v E from rfl,hD,
    show ((shortCurve p)⁄(LocalField v)).Δ = (algebraMap K (LocalField v)) (shortCurve p).Δ from map_Δ _ _,
    completionOrder_algebraMap v (show (shortCurve p).Δ ≠ 0 from (shortCurve p).Δ'.ne_zero),
    ← hp]
  change coeffOrder v ((shortCurve p).Δ':K) =
    ordPrime K v (shortCurve p).Δ' - 12*contentOrder v p
  rw [coeffOrder_unit,hprim,mul_zero,sub_zero]

end SelmerRank
