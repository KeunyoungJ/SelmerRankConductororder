import SelmerRank.LargeRecordTail
import SelmerRank.RawIdealPacking
import SelmerRank.SieveIndices

set_option autoImplicit false
noncomputable section
open Filter NumberField WeierstrassCurve
open scoped Classical NumberField nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def rawDiscOrder (p : Pair K) (v : FinitePrime K) : ℤ :=
  ordPrime K v (shortCurve p).Δ'

def rawRecordOrder (S : Finset (FinitePrime K)) (p : Pair K) (v : FinitePrime K) : ℤ :=
  if v ∈ S ∨ 2 ≤ rawDiscOrder p v then rawDiscOrder p v else 0

def rawRecordNorm (S : Finset (FinitePrime K)) (p : Pair K) : ℝ :=
  orderProduct (rawRecordOrder S p)

def commonPrimeOrder (p : Pair K) (v : FinitePrime K) : ℕ :=
  if 1 ≤ coeffOrder v p.val.1 ∧ 1 ≤ coeffOrder v p.val.2 then 1 else 0

theorem commonPrimeOrder_cofinite (p : Pair K) :
    ∀ᶠ v in cofinite, commonPrimeOrder p v = 0 := by
  filter_upwards [coeffOrder_cofinite p.val.1] with v hv
  simp [commonPrimeOrder,hv]

def commonPrimeIdeal (p : Pair K) : IntegralContent K :=
  integralIdealOfOrders (commonPrimeOrder p) (commonPrimeOrder_cofinite p)

theorem commonPrimeIdeal_divides (a : IntegralContent K) (Z : ℝ) (p : Pair K) (hp : p ∈ rawPairs a Z) :
    p ∈ rawIdealDivisible a Z (commonPrimeIdeal p) := by
  have hi := rawPair_coeff_integral a Z p hp
  have hreg := (mem_rawPairs a Z p).mp hp
  have hnonzero : ((commonPrimeIdeal p).val:NFFractionalIdeal K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero (commonPrimeIdeal p).property)
  have hcount (v : FinitePrime K) :
      FractionalIdeal.count K v ((commonPrimeIdeal p).val:NFFractionalIdeal K) = commonPrimeOrder p v :=
    idealOfOrders_count _ (commonPrimeOrder_cofinite p) v
  refine Finset.mem_filter.mpr ⟨hp,?_,?_⟩
  · rw [fractionalIdeal_mem_iff_orders _ hnonzero]
    right
    intro v
    rw [hcount]
    have h0 := ((fractionalIdeal_mem_iff_orders (1:NFFractionalIdeal K) one_ne_zero _).mp hi.1).resolve_left hreg.1 v
    rw [FractionalIdeal.count_one] at h0
    unfold commonPrimeOrder
    split <;> simp_all
  · rw [fractionalIdeal_mem_iff_orders _ hnonzero]
    right
    intro v
    rw [hcount]
    have h0 := ((fractionalIdeal_mem_iff_orders (1:NFFractionalIdeal K) one_ne_zero _).mp hi.2).resolve_left hreg.2.1 v
    rw [FractionalIdeal.count_one] at h0
    unfold commonPrimeOrder
    split <;> simp_all

def recordFixedOrder (a : IntegralContent K) (S : Finset (FinitePrime K)) (v : FinitePrime K) : ℤ :=
  if v ∈ S then 12*contentAt a v + localConductorBound v else 0

theorem recordFixedOrder_cofinite (a : IntegralContent K) (S : Finset (FinitePrime K)) :
    ∀ᶠ v in cofinite, recordFixedOrder a S v = 0 := by
  apply eventually_cofinite.mpr
  apply S.finite_toSet.subset
  intro v hv
  by_contra hn
  exact hv (by simp [recordFixedOrder,show v ∉ S from hn])

theorem rawRecordOrder_le (hC : LocalConductorInput K) (a c : IntegralContent K)
    (S : Finset (FinitePrime K)) (hS : wildPlaces K ∪ contentSupport a ⊆ S)
    (p : Pair K) (ha : p.val.1 ≠ 0) (hb : p.val.2 ≠ 0)
    (hc : contentIdeal p = (a.val:NFFractionalIdeal K)*(c.val:NFFractionalIdeal K))
    (v : FinitePrime K) :
    rawRecordOrder S p v ≤ recordFixedOrder a S v + contentAt c v * 13 +
      (quotientExponent hC (pairClass p) v:ℤ)*3 + (commonPrimeOrder p v:ℤ)*2 := by
  let E := pairClass p
  let l := primitiveDisc v E
  let f := (actualConductorData hC).exponent E v
  have hq : (quotientExponent hC E v:ℤ) = l-f := quotientExponent_eq hC E v
  have hfa : (f:ℤ) ≤ l := actualConductor_le_primitiveDisc hC E v
  have hca := contentAt_nonneg a v
  have hcc := contentAt_nonneg c v
  have hco := excess_content_order a c p v hc
  rw [normalizedAt_content] at hco
  have hd : rawDiscOrder p v = 12*(contentAt a v+contentAt c v)+l := by
    change ordPrime K v (shortCurve p).Δ' = _
    have hl : l = ordPrime K v (shortCurve p).Δ'-12*contentOrder v p := rfl
    omega
  change rawRecordOrder S p v ≤ recordFixedOrder a S v + contentAt c v*13 +
    (quotientExponent hC E v:ℤ)*3 + (commonPrimeOrder p v:ℤ)*2
  rw [hq]
  by_cases hs : v ∈ S
  · have hf : f ≤ localConductorBound v := by
      rw [show f = (actualConductorData hC).exponent E v from rfl,actualConductor_exponent_eq]
      exact (localConductorExponent_spec v hC _ (localClassCurve_disc_ne_zero v E)).2
    simp only [rawRecordOrder,hs,true_or,ite_true,recordFixedOrder,hd]
    omega
  · have hav : contentAt a v = 0 := contentAt_zero_of_not_mem a v (fun hv => hs (hS (Finset.mem_union_right _ hv)))
    have hw : (6:𝓞 K) ∉ v.asIdeal := fun hv => hs (hS (Finset.mem_union_left _ ((mem_wildPlaces v).mpr hv)))
    have hf : f = tameFormula v E := by
      rw [show f = (actualConductorData hC).exponent E v from rfl,actualConductor_exponent_eq,tame_localConductor_eq hC v E hw]
    have hf2 : f ≤ 2 := by rw [hf]; unfold tameFormula; split <;> first | exact le_rfl | split <;> omega
    have hj : f = 2 → commonPrimeOrder p v = 1 := by
      intro hf'
      have hmin : primitiveMin v E ≠ 0 := by
        intro hz
        rw [hf,tameFormula,hz,ite_eq_left rfl] at hf'
        split at hf' <;> omega
      change weightedOrder v p % 12 ≠ 0 at hmin
      have hc0 : 0 ≤ contentOrder v p := by omega
      have hi := nonnegative_content_orders p v hc0
      simp only [weightedOrder,ha,hb,ite_false] at hmin
      unfold commonPrimeOrder
      split <;> omega
    simp only [recordFixedOrder,hs,ite_false,rawRecordOrder,false_or,hd,hav,zero_add]
    split
    · by_cases h : f = 2 ∧ l = 2
      · rw [hj h.1]
        omega
      · by_cases he : l = 1 ∧ f = 1
        · omega
        · omega
    · omega

theorem rawRecordNorm_le (hC : LocalConductorInput K) (a c : IntegralContent K)
    (S : Finset (FinitePrime K)) (hS : wildPlaces K ∪ contentSupport a ⊆ S)
    (p : Pair K) (ha : p.val.1 ≠ 0) (hb : p.val.2 ≠ 0)
    (hc : contentIdeal p = (a.val:NFFractionalIdeal K)*(c.val:NFFractionalIdeal K)) :
    rawRecordNorm S p ≤ orderProduct (recordFixedOrder a S) * excessNorm c^13 *
      ((conductorQuotientIdeal hC (pairClass p)).absNorm:ℝ)^3 * excessNorm (commonPrimeIdeal p)^2 := by
  let E := pairClass p
  have h₁ := recordFixedOrder_cofinite a S
  have h₂ := contentAt_cofinite c
  have h₃ : ∀ᶠ v in cofinite, (quotientExponent hC E v:ℤ)=0 :=
    (quotientExponent_cofinite hC E).mono (fun v hv => by simp [hv])
  have h₄ : ∀ᶠ v in cofinite, (commonPrimeOrder p v:ℤ)=0 :=
    (commonPrimeOrder_cofinite p).mono (fun v hv => by simp [hv])
  have h₂' : ∀ᶠ v in cofinite, contentAt c v*13=0 := h₂.mono (fun v hv => by simp [hv])
  have h₃' : ∀ᶠ v in cofinite, (quotientExponent hC E v:ℤ)*3=0 := h₃.mono (fun v hv => by simp [hv])
  have h₄' : ∀ᶠ v in cofinite, (commonPrimeOrder p v:ℤ)*2=0 := h₄.mono (fun v hv => by simp [hv])
  have h₁₂ : ∀ᶠ v in cofinite, recordFixedOrder a S v+contentAt c v*13=0 :=
    (h₁.and h₂').mono (fun v ⟨h,h'⟩ => by simp [h,h'])
  have h₁₂₃ : ∀ᶠ v in cofinite, recordFixedOrder a S v+contentAt c v*13+(quotientExponent hC E v:ℤ)*3=0 :=
    (h₁₂.and h₃').mono (fun v ⟨h,h'⟩ => by simp [h,h'])
  have hh := orderProduct_mono (rawRecordOrder S p)
      (fun v => recordFixedOrder a S v+contentAt c v*13+(quotientExponent hC E v:ℤ)*3+(commonPrimeOrder p v:ℤ)*2)
    ((ordPrime_cofinite (shortCurve p).Δ').mono (fun v hv => by simp [rawRecordOrder,rawDiscOrder,hv]))
    ((h₁₂₃.and h₄').mono fun v ⟨h,h'⟩ => by simp [h,h'])
    (rawRecordOrder_le hC a c S hS p ha hb hc)
  rw [orderProduct_add _ _ h₁₂₃ h₄',orderProduct_add _ _ h₁₂ h₃',orderProduct_add _ _ h₁ h₂',
    orderProduct_int_mul _ _ h₂,orderProduct_int_mul _ _ h₃,orderProduct_int_mul _ _ h₄,
    ← integralContent_norm_orders c,← idealOfOrders_norm _ (quotientExponent_cofinite hC E),
    ← idealOfOrders_norm _ (commonPrimeOrder_cofinite p)] at hh
  simpa [rawRecordNorm,excessNorm,conductorQuotientIdeal,commonPrimeIdeal,integralIdealOfOrders,E] using hh

end SelmerRank
