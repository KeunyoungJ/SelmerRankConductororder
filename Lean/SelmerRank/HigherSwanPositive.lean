import SelmerRank.HigherSwanConductor
import SelmerRank.HigherSwanWildGroup
import SelmerRank.HigherSwanAdditive

/-! The remaining wild estimates concern positive Swan terms and
nontrivial first ramification groups. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField WeierstrassCurve Filter
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

structure PositiveSwanInput (K : Type) [Field K] [NumberField K] : Prop where
  divisible : ∀ (v : FinitePrime K), residueCharacteristic v = 2 →
    ∀ W : WeierstrassCurve (LocalField v), W.Δ ≠ 0 →
      (∃ σ ∈ localLowerGroup v (localDivisionField v W) 1, σ ≠ 1) →
      ∀ᶠ n : ℕ in atTop, Nat.card (localLowerGroup v (localDivisionField v W) 0) ∣
        ∑ i ∈ Finset.range n, localSwanTerm v W (i+1)
  additive : ∀ (v : FinitePrime K), residueCharacteristic v < 5 →
    ∀ (W : WeierstrassCurve (LocalField v)), W.Δ ≠ 0 →
    ∀ (s : ℕ), 0 < s → IsLocalSwan v W s →
    ∀ C : VariableChange (LocalField v), (C • W).HasAdditiveReduction (LocalIntegers v) →
      2+s ≤ localConductorBound v ∧ 2+(s:ℤ) ≤ completionOrder v (C • W).Δ

theorem wild_conductor_of_positive (H : PositiveSwanInput K) : WildConductorInput K := by
  constructor
  · intro v hv W hW
    by_cases h : ∃ σ ∈ localLowerGroup v (localDivisionField v W) 1, σ ≠ 1
    · exact H.divisible v hv W hW h
    push Not at h
    have hs := local_swan_unramified v W hW h
    apply (local_swan_exists_iff v W hW).mp
    exact ⟨0,hs⟩
  · intro v hv W hW s hs C ha
    by_cases h : 0 < s
    · exact H.additive v hv W hW s h hs C ha
    have hΔ : (C • W).Δ ≠ 0 := by
      rw [variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hW
    have hd := local_wild_depth v hv _ ha hΔ
    unfold localConductorBound
    omega

end SelmerRank.HigherRecord

