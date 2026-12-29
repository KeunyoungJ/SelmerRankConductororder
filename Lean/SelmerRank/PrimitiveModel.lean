import SelmerRank.RegularMoment

set_option autoImplicit false
noncomputable section
open IsDedekindDomain HeightOneSpectrum WeierstrassCurve
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem ordPrime_zpow (v : FinitePrime K) (x : Kˣ) (n : ℤ) :
    ordPrime K v (x^n) = n*ordPrime K v x := by
  rw [ordPrime,map_zpow,Int.toAdd_zpow,ordPrime]
  ring

theorem valuation_eq_exp_coeffOrder (v : FinitePrime K) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-coeffOrder v x) := by
  have h := v.valuationOfNeZero_eq (Units.mk0 x hx)
  change _ = v.valuation K x at h
  rw [← h,coeffOrder,dite_eq_right hx,ordPrime,neg_neg]
  rfl

theorem uniformizer_ord_exists (v : FinitePrime K) : ∃ d : Kˣ, ordPrime K v d = 1 := by
  obtain ⟨π,hπ⟩ := v.valuation_exists_uniformizer K
  have hne : π ≠ 0 := by
    intro h
    rw [h,map_zero] at hπ
    exact (WithZero.exp_ne_zero hπ.symm).elim
  refine ⟨Units.mk0 π hne,?_⟩
  rw [valuation_eq_exp_coeffOrder v hne] at hπ
  have h := WithZero.exp_injective hπ
  rw [← coeffOrder_unit v (Units.mk0 π hne)]
  change -coeffOrder v π = (-1:ℤ) at h
  change coeffOrder v π = 1
  omega

/-- Choose a short pair over K that is primitive at the one chosen place.
It represents the same K-isomorphism class. -/
theorem primitive_pair_exists (v : FinitePrime K) (E : IsoClass K) :
    ∃ p : Pair K, Quotient.mk (scale K 2) p = E ∧ contentOrder v p = 0 := by
  obtain ⟨d,hd⟩ := uniformizer_ord_exists v
  let u := d ^ (-contentOrder v E.out)
  let p := twistPair (u^2) E.out
  refine ⟨p,?_,?_⟩
  · rw [← Quotient.out_eq E]
    symm
    apply Quotient.sound
    refine ⟨u,?_,?_⟩ <;> dsimp [p,twistPair] <;> rw [← pow_mul]
  · rw [show p = twistPair (u^2) E.out from rfl,contentOrder_twistPair_sq,ordPrime_zpow,hd]
    ring

theorem primitive_pair_weightedOrder (v : FinitePrime K) (p : Pair K)
    (hp : contentOrder v p = 0) :
    0 ≤ weightedOrder v p ∧ weightedOrder v p < 12 := by
  unfold contentOrder at hp
  omega

theorem primitive_pair_orders (v : FinitePrime K) (p : Pair K)
    (hp : contentOrder v p = 0) :
    0 ≤ coeffOrder v p.val.1 ∧ 0 ≤ coeffOrder v p.val.2 ∧
      ((p.val.1 ≠ 0 ∧ coeffOrder v p.val.1 < 4) ∨
        (p.val.2 ≠ 0 ∧ coeffOrder v p.val.2 < 6)) := by
  have h := primitive_pair_weightedOrder v p hp
  by_cases ha : p.val.1 = 0
  · have hb : p.val.2 ≠ 0 := fun h => p.property (by simp [ha,h])
    simp [weightedOrder,ha] at h
    simp [ha,hb,coeffOrder]
    have h' : 0 ≤ coeffOrder v p.val.2 ∧ coeffOrder v p.val.2 < 6 := by omega
    simpa [coeffOrder,hb] using h'
  · by_cases hb : p.val.2 = 0
    · simp [weightedOrder,ha,hb] at h
      have h' : 0 ≤ coeffOrder v p.val.1 ∧ coeffOrder v p.val.1 < 4 := by omega
      simpa [ha,hb,coeffOrder] using h'
    · simp only [weightedOrder,ite_eq_right ha,ite_eq_right hb] at h
      refine ⟨by omega,by omega,?_⟩
      by_cases hA : coeffOrder v p.val.1 < 4
      · exact Or.inl ⟨ha,hA⟩
      · exact Or.inr ⟨hb,by omega⟩

abbrev LocalField (v : FinitePrime K) := v.adicCompletion K
abbrev LocalIntegers (v : FinitePrime K) := v.adicCompletionIntegers K

def localValuation (v : FinitePrime K) : Valuation (LocalField v) (WithZero (Multiplicative ℤ)) :=
  Valued.v

theorem localValuation_algebraMap (v : FinitePrime K) (x : K) :
    localValuation v (algebraMap K (LocalField v) x) = v.valuation K x :=
  v.valuedAdicCompletion_eq_valuation' x

theorem localValuation_algebraMap_exp (v : FinitePrime K) {x : K} (hx : x ≠ 0) :
    localValuation v (algebraMap K (LocalField v) x) = WithZero.exp (-coeffOrder v x) := by
  rw [localValuation_algebraMap,valuation_eq_exp_coeffOrder v hx]

theorem localValuation_le_one_iff (v : FinitePrime K) (x : LocalField v) :
    localValuation v x ≤ 1 ↔
      (IsDiscreteValuationRing.maximalIdeal (LocalIntegers v)).valuation (LocalField v) x ≤ 1 := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := (adicCompletionIntegers.integers K v).exists_of_le_one h
    rw [← hr]
    exact valuation_le_one _ r
  · intro h
    obtain ⟨r,hr⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h
    rw [← hr]
    exact (adicCompletionIntegers.integers K v).map_le_one r

theorem localValuation_eq_one_iff (v : FinitePrime K) (x : LocalField v) :
    localValuation v x = 1 ↔
      (IsDiscreteValuationRing.maximalIdeal (LocalIntegers v)).valuation (LocalField v) x = 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := localValuation_le_one_iff v x⁻¹
  rw [map_inv₀,map_inv₀,inv_le_one₀ (zero_lt_iff.mpr ((localValuation v).ne_zero_iff.mpr hx)),
    inv_le_one₀ (zero_lt_iff.mpr (((IsDiscreteValuationRing.maximalIdeal (LocalIntegers v)).valuation
      (LocalField v)).ne_zero_iff.mpr hx))] at h
  exact (le_antisymm_iff.trans (and_congr (localValuation_le_one_iff v x) h)).trans le_antisymm_iff.symm

theorem localValuation_algebraMap_le_one (v : FinitePrime K) (x : K) (hx : 0 ≤ coeffOrder v x) :
    localValuation v (algebraMap K (LocalField v) x) ≤ 1 := by
  by_cases hx' : x = 0
  · simp [hx']
  · rw [localValuation_algebraMap_exp v hx', ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega

theorem localShortCurve_integral (v : FinitePrime K) (p : Pair K)
    (hp : contentOrder v p = 0) :
    IsIntegral (LocalIntegers v) ((shortCurve p)⁄(LocalField v)) := by
  obtain ⟨ha,hb,_⟩ := primitive_pair_orders v p hp
  refine IsIntegral.mk ⟨⟨0,0,0,
    ⟨algebraMap K (LocalField v) p.val.1,localValuation_algebraMap_le_one v _ ha⟩,
    ⟨algebraMap K (LocalField v) p.val.2,localValuation_algebraMap_le_one v _ hb⟩⟩,?_⟩
  ext <;> simp [shortCurve,WeierstrassCurve.baseChange]

/-- An integral equation with unit discriminant is minimal and good. -/
theorem goodReduction_of_valued_discriminant (v : FinitePrime K) (M : WeierstrassCurve (LocalField v))
    (hi : IsIntegral (LocalIntegers v) M) (hd : localValuation v M.Δ = 1) :
    HasGoodReduction (LocalIntegers v) M := by
  let := hi
  have hD := (localValuation_eq_one_iff v M.Δ).mp hd
  have hmin : IsMinimal (LocalIntegers v) M := by
    refine ⟨⟨by simpa only [one_smul] using hi,?_⟩⟩
    intro C hC _
    change (valuation_Δ_aux (LocalIntegers v) (C • M)).val ≤
      (valuation_Δ_aux (LocalIntegers v) (1 • M)).val
    rw [one_smul]
    have hh : (valuation_Δ_aux (LocalIntegers v) M).val = 1 := by
      simpa only [valuation_Δ_aux_eq_of_isIntegral] using hD
    rw [hh]
    exact (valuation_Δ_aux (LocalIntegers v) (C • M)).property
  exact hasGoodReduction_iff _ _ |>.mpr ⟨hmin,hD⟩

theorem goodAt_of_primitiveDisc_zero (v : FinitePrime K) (E : IsoClass K)
    (h : primitiveDisc v E = 0) : GoodAt v (shortCurve E.out) := by
  obtain ⟨p,hp,hprim⟩ := primitive_pair_exists v E
  have hd : ordPrime K v (shortCurve p).Δ' = 0 := by
    rw [← hp] at h
    change ordPrime K v (shortCurve p).Δ' - 12 * contentOrder v p = 0 at h
    omega
  rw [← hp, goodAt_out_iff]
  refine ⟨1,?_⟩
  rw [one_smul]
  apply goodReduction_of_valued_discriminant v _ (localShortCurve_integral v p hprim)
  rw [show ((shortCurve p)⁄(LocalField v)).Δ = (algebraMap K (LocalField v)) (shortCurve p).Δ from map_Δ _ _,
    localValuation_algebraMap_exp v (show (shortCurve p).Δ ≠ 0 from (shortCurve p).Δ'.ne_zero)]
  change WithZero.exp (-coeffOrder v ((shortCurve p).Δ' : K)) = 1
  rw [coeffOrder_unit,hd,neg_zero,WithZero.exp_zero]

theorem tame_zero_goodAt (v : FinitePrime K) (E : IsoClass K)
    (h : tameFormula v E = 0) : GoodAt v (shortCurve E.out) := by
  apply goodAt_of_primitiveDisc_zero v E
  unfold tameFormula at h
  split at h
  · split at h <;> simp_all
  · simp at h

theorem WildExponents.goodAt_of_tame (W : WildExponents K)
    (hw : ∀ E v, v ∈ wildPlaces K → W.f E v = 0 → GoodAt v (shortCurve E.out)) :
    ∀ E v, W.exponent E v = 0 → GoodAt v (shortCurve E.out) := by
  intro E v he
  by_cases h : (6:𝓞 K) ∈ v.asIdeal
  · exact hw E v ((mem_wildPlaces v).mpr h) (by simpa [WildExponents.exponent,h] using he)
  · exact tame_zero_goodAt v E (by simpa [WildExponents.exponent,h] using he)

end SelmerRank
