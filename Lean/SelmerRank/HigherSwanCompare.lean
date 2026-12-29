import SelmerRank.HigherShortPerturb
import SelmerRank.HigherSwanTruncation

/-! A common division field with the same fixed torsion counts gives
identical Swan exponents. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
variable (W V : WeierstrassCurve (LocalField v))
local notation "Ω" => AlgebraicClosure F

def LocalTorsionMatch : Prop :=
  localDivisionField v W = localDivisionField v V ∧
    ∀ i, Nat.card (localFixedTorsion v W i) = Nat.card (localFixedTorsion v V i)

theorem local_swan_compare (h : LocalTorsionMatch v W V) (s : ℕ) :
    IsLocalSwan v W s ↔ IsLocalSwan v V s := by
  have he (i : ℕ) : localSwanTerm v W i = localSwanTerm v V i := by
    unfold localSwanTerm
    rw [h.2,congrArg (fun L : IntermediateField F Ω => Nat.card (localLowerGroup v L i)) h.1]
  have hf := congrArg (fun L : IntermediateField F Ω => FiniteDimensional F L) h.1
  have hg := congrArg (fun L : IntermediateField F Ω => Nat.card (localLowerGroup v L 0)) h.1
  unfold IsLocalSwan
  dsimp only
  simp only [hf,hg,h.2,he]

theorem local_conductor_same_type (hC : LocalConductorInput K) (h : LocalTorsionMatch v W V)
    (hW : W.Δ ≠ 0) (hV : V.Δ ≠ 0) (C : VariableChange F)
    (h₁ : (C • W).IsMinimal A) (h₂ : (C • V).IsMinimal A)
    (hΔ : w (C • W).Δ = w (C • V).Δ)
    (h₄ : w (C • W).c₄ = 1 ↔ w (C • V).c₄ = 1) :
    localConductorExponent v hC W = localConductorExponent v hC V := by
  let := h₁
  let := h₂
  have he : (C • W).HasGoodReduction A ↔ (C • V).HasGoodReduction A := by
    rw [hasGoodReduction_iff,hasGoodReduction_iff,←localValuation_eq_one_iff,
      ←localValuation_eq_one_iff,hΔ]
    simp [h₁,h₂]
  have he' : (C • W).HasMultiplicativeReduction A ↔ (C • V).HasMultiplicativeReduction A := by
    rw [hasMultiplicativeReduction_iff,hasMultiplicativeReduction_iff,←localValuation_eq_one_iff,
      ←localValuation_eq_one_iff,h₄]
    have hl (X : WeierstrassCurve F) (hx : X.IsMinimal A) :
        (IsDiscreteValuationRing.maximalIdeal A).valuation F X.Δ < 1 ↔ w X.Δ ≠ 1 := by
      let := hx
      have h₀ := local_integral_discriminant v X (inferInstance)
      rw [(localValuation_eq_one_iff v X.Δ).ne]
      exact (lt_iff_le_and_ne.trans (and_iff_right ((localValuation_le_one_iff v _).mp h₀)))
    rw [hl _ h₁,hl _ h₂,hΔ]
    simp [h₁,h₂]
  have hu := (localConductorExponent_spec v hC W hW).1.2 C h₁
  have hv := (localConductorExponent_spec v hC V hV).1.2 C h₂
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
    (W:=C • W) A with hg|hm|ha
  · exact (hu.1 hg).trans (hv.1 (he.mp hg)).symm
  · exact (hu.2.1 hm).trans (hv.2.1 (he'.mp hm)).symm
  have hb : (C • V).HasAdditiveReduction A := by
    rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction (W:=C • V) A with g|m|a
    · exact (ha.not_hasGoodReduction A (he.mpr g)).elim
    · exact (ha.not_hasMultiplicativeReduction A (he'.mpr m)).elim
    · exact a
  obtain ⟨s,hs,hc⟩ := hu.2.2 ha
  obtain ⟨t,ht,hd⟩ := hv.2.2 hb
  rw [hc,hd,IsLocalSwan.unique v ((local_swan_compare v W V h s).mp hs) ht]

theorem local_short_conductor_compare [W.IsShortNF] [V.IsShortNF] (hC : LocalConductorInput K)
    (h : LocalTorsionMatch v W V) (hW : W.IsIntegral A) (hV : V.IsIntegral A)
    (hn : W.Δ ≠ 0) (hn' : V.Δ ≠ 0) (hΔ : w W.Δ = w V.Δ)
    (h₄ : w (V.a₄-W.a₄) < w W.Δ * w 12) (h₆ : w (V.a₆-W.a₆) < w W.Δ) :
    localConductorExponent v hC W = localConductorExponent v hC V := by
  obtain ⟨C,hmin⟩ := W.exists_isMinimal A
  let := hmin
  apply local_conductor_same_type v W V hC h hn hn' C hmin
    (local_short_minimal_transfer v W V C hW hV hΔ h₄ h₆ hmin)
  · rw [variableChange_Δ,variableChange_Δ,map_mul,map_mul,hΔ]
  · exact local_short_c4_compare v W V C hW (inferInstance) h₄

end SelmerRank.HigherRecord

