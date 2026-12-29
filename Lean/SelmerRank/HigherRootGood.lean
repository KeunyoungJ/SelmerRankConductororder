import SelmerRank.RootNumbers

/-! The normalization of the local sign at good reduction can be checked
on minimal models with unit discriminant. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (hC : LocalConductorInput K) (W : WeierstrassCurve (LocalField v))

theorem local_good_iff_zero (hW : W.Δ ≠ 0)
    (C : VariableChange (LocalField v)) (h : (C • W).IsMinimal (LocalIntegers v)) :
    localConductorExponent v hC W = 0 ↔ localValuation v (C • W).Δ = 1 := by
  let := h
  have hc := (localConductorExponent_spec v hC W hW).1.2 C h
  constructor
  · intro h₀
    rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
      (W:=C • W) (LocalIntegers v) with hg|hm|ha
    · exact (localValuation_eq_one_iff v _).mpr hg.goodReduction
    · exact (Nat.zero_ne_one (h₀.symm.trans (hc.2.1 hm))).elim
    · obtain ⟨s,_,he⟩ := hc.2.2 ha
      omega
  · intro h₁
    apply hc.1
    rw [hasGoodReduction_iff]
    exact ⟨h,(localValuation_eq_one_iff v _).mp h₁⟩

theorem root_good_of_unit (bit : (v : FinitePrime K) → WeierstrassCurve (LocalField v) → ZMod 2)
    (hchange : ∀ v (W : WeierstrassCurve (LocalField v)) (D : VariableChange (LocalField v)),
      W.Δ ≠ 0 → bit v (D • W) = bit v W)
    (hunit : ∀ v (W : WeierstrassCurve (LocalField v)), W.IsMinimal (LocalIntegers v) →
      localValuation v W.Δ = 1 → bit v W = 0)
    (hW : W.Δ ≠ 0) (h₀ : localConductorExponent v hC W = 0) :
    bit v W = 0 := by
  obtain ⟨C,h⟩ := W.exists_isMinimal (LocalIntegers v)
  exact (hchange v W C hW).symm.trans (hunit v _ h ((local_good_iff_zero v hC W hW C h).mp h₀))

end SelmerRank.HigherRecord

