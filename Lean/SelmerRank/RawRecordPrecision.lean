import SelmerRank.RawRecordWeightedTail
import SelmerRank.RawHaarTruncation
import SelmerRank.WildStratumPrecision

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped Classical NumberField nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem rawDiscTail_congruent (v : FinitePrime K) {n j : ℕ} (hj : j ≤ n)
    {p q : LocalIntegers v × LocalIntegers v} (h : localPairCongruent v n p q) :
    p ∈ rawDiscTail v j ↔ q ∈ rawDiscTail v j :=
  localResidueIdeal_congruent hj (localDiscriminant_congruent h)

theorem rawDiscLevel_congruent (v : FinitePrime K) {n j : ℕ} (hj : j+1 ≤ n)
    {p q : LocalIntegers v × LocalIntegers v} (h : localPairCongruent v n p q) :
    p ∈ rawDiscTail v j \ rawDiscTail v (j+1) ↔ q ∈ rawDiscTail v j \ rawDiscTail v (j+1) := by
  rw [Set.mem_sdiff,Set.mem_sdiff,rawDiscTail_congruent v (by omega : j ≤ n) h,rawDiscTail_congruent v hj h]

/-- The primitive pair record with conductor exponent is determined
by j plus a fixed precision offset. -/
theorem primitive_record_linear_precision (hC : LocalConductorInput K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC) (v : FinitePrime K) :
    ∃ c : ℕ, ∀ (j f : ℕ) (p q : LocalIntegers v × LocalIntegers v),
      localPairCongruent v (j+c) p q →
      ((localPrimitive v p ∧ p ∈ rawDiscTail v j \ rawDiscTail v (j+1) ∧
        localConductorExponent v hC (localEquation v p)=f) ↔
      (localPrimitive v q ∧ q ∈ rawDiscTail v j \ rawDiscTail v (j+1) ∧
        localConductorExponent v hC (localEquation v q)=f)) := by
  obtain ⟨n,hn⟩ := uniformPrimitiveConductorPrecision hC hS hP v
  let c := max 6 (max 1 n)
  refine ⟨c,?_⟩
  have hforward (j f : ℕ) (p q : LocalIntegers v × LocalIntegers v)
      (hc : localPairCongruent v (j+c) p q)
      (hp : localPrimitive v p ∧ p ∈ rawDiscTail v j \ rawDiscTail v (j+1) ∧
        localConductorExponent v hC (localEquation v p)=f) :
      localPrimitive v q ∧ q ∈ rawDiscTail v j \ rawDiscTail v (j+1) ∧
        localConductorExponent v hC (localEquation v q)=f := by
    have hc₁ : 6 ≤ j+c := by dsimp [c]; omega
    have hc₂ : j+1 ≤ j+c := by dsimp [c]; omega
    have hc₃ : n ≤ j+c := by dsimp [c]; omega
    have hq₁ := (localPrimitive_congruent hc₁ hc).mp hp.1
    have hq₂ := (rawDiscLevel_congruent v hc₂ hc).mp hp.2.1
    have hnonzero (x : LocalIntegers v × LocalIntegers v) (hx : x ∈ rawDiscTail v j \ rawDiscTail v (j+1)) :
        localForm v x ≠ 0 := by
      intro he
      exact hx.2 (by simp [rawDiscTail,localDiscriminant,he])
    have he := hn p q hp.1 hq₁ (hnonzero p hp.2.1) (hnonzero q hq₂) (localPairCongruent_mono hc₃ hc)
    exact ⟨hq₁,hq₂,he.symm.trans hp.2.2⟩
  intro j f p q hc
  exact ⟨hforward j f p q hc,hforward j f q p (localPairCongruent_symm hc)⟩

theorem primitive_tame_conductor_precision (hC : LocalConductorInput K) (v : FinitePrime K)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (p q : LocalIntegers v × LocalIntegers v)
    (hp : localPrimitive v p) (hq : localPrimitive v q) (hpn : localForm v p ≠ 0)
    (hqn : localForm v q ≠ 0) (h : localPairCongruent v 1 p q) :
    localConductorExponent v hC (localEquation v p) = localConductorExponent v hC (localEquation v q) := by
  rw [localConductor_tame_primitive hC v p hv hp hpn,localConductor_tame_primitive hC v q hv hq hqn]
  rw [localResidueIdeal_congruent le_rfl (localForm_congruent h),localResidueIdeal_congruent le_rfl h.1]

end SelmerRank
