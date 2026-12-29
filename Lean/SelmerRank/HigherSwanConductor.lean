import SelmerRank.HigherSwanBound
import SelmerRank.HigherSwanThree
import SelmerRank.HigherSwanTruncation

/-! Local conductor input reduced to the remaining bounds at residue characteristics two and three. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField WeierstrassCurve Filter
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

structure WildConductorInput (K : Type) [Field K] [NumberField K] : Prop where
  divisible : ∀ (v : FinitePrime K), residueCharacteristic v = 2 →
    ∀ W : WeierstrassCurve (LocalField v), W.Δ ≠ 0 →
      ∀ᶠ n : ℕ in atTop, Nat.card (localLowerGroup v (localDivisionField v W) 0) ∣
        ∑ i ∈ Finset.range n, localSwanTerm v W (i+1)
  additive : ∀ (v : FinitePrime K), residueCharacteristic v < 5 →
    ∀ (W : WeierstrassCurve (LocalField v)), W.Δ ≠ 0 →
    ∀ (s : ℕ), IsLocalSwan v W s →
    ∀ C : VariableChange (LocalField v), (C • W).HasAdditiveReduction (LocalIntegers v) →
      2+s ≤ localConductorBound v ∧ 2+(s:ℤ) ≤ completionOrder v (C • W).Δ

theorem local_conductor_direct (H : WildConductorInput K) : LocalConductorInput K := by
  refine ⟨fun v W hW => ?_,fun v hv W hW => local_swan_tame v W hv hW,?_,?_⟩
  · by_cases hv : 5 ≤ residueCharacteristic v
    · exact ⟨0,local_swan_tame v W hv hW⟩
    apply (local_swan_exists_iff v W hW).mpr
    have hp := residueCharacteristic_prime v
    have h : residueCharacteristic v = 2 ∨ residueCharacteristic v = 3 := by
      interval_cases ht : residueCharacteristic v <;> simp_all <;> norm_num at hp
    rcases h with h|h
    · exact H.divisible v h W hW
    exact Eventually.of_forall (local_three_divisible v W hW h)
  · intro v W n hn
    by_cases hv : 5 ≤ residueCharacteristic v
    · exact local_tame_conductor v hv W n hn
    obtain ⟨C,hc⟩ := W.exists_isMinimal (LocalIntegers v)
    have h := hn.2 C hc
    let := hc
    have h₂ : 2 ≤ localConductorBound v := by unfold localConductorBound; omega
    rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
      (W := C • W) (LocalIntegers v) with hg|hm|ha
    · rw [h.1 hg]
      omega
    · rw [h.2.1 hm]
      omega
    · obtain ⟨s,hs,rfl⟩ := h.2.2 ha
      exact (H.additive v (not_le.mp hv) W hn.1 s hs C ha).1
  · intro v W n hn C hc
    by_cases hv : 5 ≤ residueCharacteristic v
    · exact (local_tame_bounds v hv W n hn C hc).2
    have hΔ : (C • W).Δ ≠ 0 := by
      rw [variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hn.1
    have h := hn.2 C hc
    let := hc
    rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
      (W := C • W) (LocalIntegers v) with hg|hm|ha
    · rw [h.1 hg,Nat.cast_zero]
      have he := (localValuation_eq_one_iff v _).mpr hg.goodReduction
      unfold completionOrder
      rw [he,WithZero.log_one,neg_zero]
    · rw [h.2.1 hm,Nat.cast_one]
      exact local_bad_depth v _ hΔ hm.badReduction
    · obtain ⟨s,hs,rfl⟩ := h.2.2 ha
      rw [Nat.cast_add,Nat.cast_ofNat]
      exact (H.additive v (not_le.mp hv) W hn.1 s hs C ha).2

end SelmerRank.HigherRecord

