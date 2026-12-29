import SelmerRank.IntegralPair
import SelmerRank.LocalRecord

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain WeierstrassCurve Filter
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def pairClass (p : Pair K) : IsoClass K := Quotient.mk (scale K 2) p

def contentAt (a : IntegralContent K) (v : FinitePrime K) : ℤ :=
  FractionalIdeal.count K v (a.val : NFFractionalIdeal K)

theorem contentAt_nonneg (a : IntegralContent K) (v : FinitePrime K) : 0 ≤ contentAt a v :=
  FractionalIdeal.count_coe_nonneg K v a.val

theorem contentAt_cofinite (a : IntegralContent K) :
    ∀ᶠ v in cofinite, contentAt a v = 0 :=
  FractionalIdeal.finite_factors _

def normalizedAt (a : IntegralContent K) (v : FinitePrime K) (p : Pair K) : Pair K :=
  twistPair (((globalUniformizer v)^(-contentAt a v))^2) p

theorem normalizedAt_class (a : IntegralContent K) (v : FinitePrime K) (p : Pair K) :
    pairClass (normalizedAt a v p) = pairClass p := by
  apply Quotient.sound
  apply (scale K 2).iseqv.symm
  refine ⟨(globalUniformizer v)^(-contentAt a v),?_,?_⟩ <;>
    simp [normalizedAt,twistPair,← pow_mul]

theorem normalizedAt_content (a : IntegralContent K) (v : FinitePrime K) (p : Pair K) :
    contentOrder v (normalizedAt a v p) = contentOrder v p - contentAt a v := by
  rw [normalizedAt,contentOrder_twistPair_sq,ordPrime_zpow,globalUniformizer_order,mul_one]
  ring

theorem excess_content_order (a c : IntegralContent K) (p : Pair K) (v : FinitePrime K)
    (h : contentIdeal p = (a.val:NFFractionalIdeal K)*(c.val:NFFractionalIdeal K)) :
    contentOrder v (normalizedAt a v p) = contentAt c v := by
  have ha : (a.val:NFFractionalIdeal K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero a.property)
  have hc : (c.val:NFFractionalIdeal K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero c.property)
  rw [normalizedAt_content,← contentIdeal_count,h,FractionalIdeal.count_mul _ _ ha hc]
  unfold contentAt
  ring

theorem nonnegative_content_orders (p : Pair K) (v : FinitePrime K)
    (hp : 0 ≤ contentOrder v p) :
    0 ≤ coeffOrder v p.val.1 ∧ 0 ≤ coeffOrder v p.val.2 := by
  have hh : 0 ≤ weightedOrder v p := by unfold contentOrder at hp; omega
  by_cases h₁ : p.val.1 = 0
  · simp [weightedOrder,h₁] at hh
    simp [h₁,coeffOrder]
    have h : 0 ≤ coeffOrder v p.val.2 := by omega
    simpa [coeffOrder] using h
  · by_cases h₂ : p.val.2 = 0
    · simp [weightedOrder,h₁,h₂] at hh
      have h : 0 ≤ coeffOrder v p.val.1 := by omega
      simpa [h₂,coeffOrder] using h
    · simp only [weightedOrder,ite_eq_right h₁,ite_eq_right h₂,le_min_iff] at hh
      exact ⟨by omega,by omega⟩

def integralLocalPair (v : FinitePrime K) (p : Pair K) (hp : 0 ≤ contentOrder v p) :
    LocalIntegers v × LocalIntegers v :=
  (⟨algebraMap K (LocalField v) p.val.1,
      localValuation_algebraMap_le_one v _ (nonnegative_content_orders p v hp).1⟩,
    ⟨algebraMap K (LocalField v) p.val.2,
      localValuation_algebraMap_le_one v _ (nonnegative_content_orders p v hp).2⟩)

theorem integralLocalPair_equation (v : FinitePrime K) (p : Pair K) (hp : 0 ≤ contentOrder v p) :
    localEquation v (integralLocalPair v p hp) = (shortCurve p)⁄(LocalField v) := by
  ext <;> simp [localEquation,integralLocalPair,shortCurve,WeierstrassCurve.baseChange]

theorem integralLocalPair_nonsingular (v : FinitePrime K) (p : Pair K) (hp : 0 ≤ contentOrder v p) :
    localForm v (integralLocalPair v p hp) ≠ 0 := by
  intro h
  have hh : (localEquation v (integralLocalPair v p hp)).Δ = 0 := by
    rw [localEquation_disc,localDiscriminant,h,mul_zero]
    rfl
  rw [integralLocalPair_equation] at hh
  change ((shortCurve p).map (algebraMap K (LocalField v))).Δ = 0 at hh
  rw [map_Δ] at hh
  exact (map_ne_zero_iff _ (algebraMap K (LocalField v)).injective).mpr (shortCurve p).Δ'.ne_zero hh

theorem integralLocalPair_primitive_iff (v : FinitePrime K) (p : Pair K)
    (hp : 0 ≤ contentOrder v p) :
    localPrimitive v (integralLocalPair v p hp) ↔ contentOrder v p = 0 := by
  have hA : (integralLocalPair v p hp).1 ∈ localResidueIdeal v 4 ↔
      p.val.1 = 0 ∨ 4 ≤ coeffOrder v p.val.1 := by
    change localValuation v (algebraMap K (LocalField v) p.val.1) ≤ residueThreshold 4 ↔ _
    by_cases h : p.val.1 = 0
    · simp [h,residueThreshold]
    · rw [localValuation_algebraMap_exp v h,residueThreshold,WithZero.exp_le_exp]
      simp [h]
  have hB : (integralLocalPair v p hp).2 ∈ localResidueIdeal v 6 ↔
      p.val.2 = 0 ∨ 6 ≤ coeffOrder v p.val.2 := by
    change localValuation v (algebraMap K (LocalField v) p.val.2) ≤ residueThreshold 6 ↔ _
    by_cases h : p.val.2 = 0
    · simp [h,residueThreshold]
    · rw [localValuation_algebraMap_exp v h,residueThreshold,WithZero.exp_le_exp]
      simp [h]
  rw [localPrimitive,hA,hB]
  by_cases h₁ : p.val.1 = 0
  · have h₂ : p.val.2 ≠ 0 := fun h => p.property (by simp [h₁,h])
    simp [h₁,h₂,contentOrder,weightedOrder] at hp ⊢
    omega
  · by_cases h₂ : p.val.2 = 0
    · simp [h₁,h₂,contentOrder,weightedOrder] at hp ⊢
      omega
    · simp [h₁,h₂,contentOrder_regular v p h₁ h₂] at hp ⊢
      omega

theorem integralLocalPair_quotient (hC : LocalConductorInput K) (v : FinitePrime K)
    (p : Pair K) (hp : 0 ≤ contentOrder v p) (hprim : contentOrder v p = 0) :
    localQuotientOrder hC v (integralLocalPair v p hp) = quotientExponent hC (pairClass p) v := by
  let q := integralLocalPair v p hp
  have hn := integralLocalPair_nonsingular v p hp
  have hdisc : (localNatOrder v (localDiscriminant v q):ℤ) = primitiveDisc v (pairClass p) := by
    rw [← completionOrder_localNatOrder v _ (localDisc_nonzero v q hn),
      ← localEquation_disc,integralLocalPair_equation]
    change completionOrder v (((shortCurve p).map (algebraMap K (LocalField v))).Δ) =
      ordPrime K v (shortCurve p).Δ' - 12*contentOrder v p
    rw [map_Δ,completionOrder_algebraMap v (show (shortCurve p).Δ ≠ 0 from (shortCurve p).Δ'.ne_zero),
      show (shortCurve p).Δ = ((shortCurve p).Δ':K) from rfl,coeffOrder_unit,hprim,mul_zero,sub_zero]
  have he : localConductorExponent v hC (localEquation v q) = (actualConductorData hC).exponent (pairClass p) v := by
    rw [integralLocalPair_equation]
    exact (actualConductor_representative v hC _ p rfl).symm
  have hle := localConductor_le_disc hC v q hn
  unfold localQuotientOrder
  change localNatOrder v (localDiscriminant v q) - localConductorExponent v hC (localEquation v q) = _
  apply Int.ofNat_inj.mp
  rw [Int.ofNat_sub hle,hdisc,he,quotientExponent_eq]

def prescribedLocalPair (a c : IntegralContent K) (p : Pair K) (v : FinitePrime K)
    (h : contentIdeal p = (a.val:NFFractionalIdeal K)*(c.val:NFFractionalIdeal K)) :
    LocalIntegers v × LocalIntegers v :=
  integralLocalPair v (normalizedAt a v p) (by rw [excess_content_order a c p v h]; exact contentAt_nonneg c v)

/-- The exact local tests on a raw lattice pair. Nonprimitive places
never contribute positive sieve choices. -/
theorem prescribedLocalPair_stratum (hC : LocalConductorInput K) (a c : IntegralContent K)
    (p : Pair K) (v : FinitePrime K)
    (h : contentIdeal p = (a.val:NFFractionalIdeal K)*(c.val:NFFractionalIdeal K)) (j : ℕ) :
    prescribedLocalPair a c p v h ∈ localQuotientStratum hC v j ↔
      contentAt c v = 0 ∧ quotientExponent hC (pairClass p) v = j := by
  unfold prescribedLocalPair localQuotientStratum
  change (localPrimitive v _ ∧ localForm v _ ≠ 0 ∧ localQuotientOrder hC v _ = j) ↔ _
  rw [integralLocalPair_primitive_iff,excess_content_order a c p v h]
  constructor
  · rintro ⟨hc,_,hj⟩
    refine ⟨hc,?_⟩
    rw [integralLocalPair_quotient hC v _ _ ((excess_content_order a c p v h).trans hc),
      normalizedAt_class] at hj
    exact hj
  · rintro ⟨hc,hj⟩
    refine ⟨hc,integralLocalPair_nonsingular _ _ _,?_⟩
    rw [integralLocalPair_quotient hC v _ _ ((excess_content_order a c p v h).trans hc),
      normalizedAt_class,hj]

end SelmerRank
