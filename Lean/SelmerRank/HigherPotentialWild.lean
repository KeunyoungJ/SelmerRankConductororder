import SelmerRank.HigherPotentialConductor

/-! Only wild places and models with at least one additive reduction
remain in the potentially multiplicative comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)

def WildPotentialInput : Prop :=
  ∀ (v : FinitePrime K), residueCharacteristic v < 5 →
    ∀ (W V : WeierstrassCurve (LocalField v)), W.IsMinimal (LocalIntegers v) →
      V.IsMinimal (LocalIntegers v) → W.Δ ≠ 0 → V.Δ ≠ 0 →
      1 < localValuation v (W.c₄^3/W.Δ) → 1 < localValuation v (V.c₄^3/V.Δ) →
      (W.HasAdditiveReduction (LocalIntegers v) ∨ V.HasAdditiveReduction (LocalIntegers v)) →
      (∃ u : LocalField v, u ≠ 0 ∧ -V.c₆/V.c₄ = u^2 * (-W.c₆/W.c₄)) →
      localConductorExponent v hC W = localConductorExponent v hC V

variable (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v

theorem local_potential_reduction (hW : W.Δ ≠ 0) (h : 1 < w (W.c₄^3/W.Δ)) (hmin : W.IsMinimal A) :
    W.HasAdditiveReduction A ∨ localConductorExponent v hC W = 1 := by
  let := hmin
  have hd := (local_potential_invariants v W hW h).2.2.2
  have hi : w W.c₄ ≤ 1 := by
    rw [←integralModel_c₄_eq A W]
    exact (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.integers K v).map_le_one _
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction (W:=W) A with hg|hm|ha
  · have he := (localValuation_eq_one_iff v _).mpr hg.goodReduction
    exact (hd.not_ge ((pow_le_one₀ zero_le hi).trans he.ge)).elim
  · have he := (localConductorExponent_spec v hC W hW).1.2 1 (by rwa [one_smul])
    exact Or.inr (he.2.1 (by rwa [one_smul]))
  · exact Or.inl ha

theorem local_potential_direct (H : WildPotentialInput hC) : PotentiallyMultiplicativeInput hC := by
  intro v W V hW hV h h' hu
  by_cases hv : 5 ≤ residueCharacteristic v
  · exact local_potential_tame v W V hC hv hW hV h h' hu
  obtain ⟨C,h₁⟩ := W.exists_isMinimal (LocalIntegers v)
  obtain ⟨D,h₂⟩ := V.exists_isMinimal (LocalIntegers v)
  let : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hW)
  let : V.IsElliptic := V.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hV)
  have hw := (C • W).Δ'.ne_zero
  have hx := (D • V).Δ'.ne_zero
  obtain ⟨ha,hb⟩ := local_potential_change v W C
  obtain ⟨hc,hd⟩ := local_potential_change v V D
  have hy : 1 < localValuation v ((C • W).c₄^3/(C • W).Δ) := ha.symm ▸ h
  have hz : 1 < localValuation v ((D • V).c₄^3/(D • V).Δ) := hc.symm ▸ h'
  rw [←localConductorExponent_change v W C hC,←localConductorExponent_change v V D hC]
  by_cases e : (C • W).HasAdditiveReduction (LocalIntegers v) ∨ (D • V).HasAdditiveReduction (LocalIntegers v)
  · apply H v (not_le.mp hv) _ _ h₁ h₂ hw hx hy hz e
    obtain ⟨u,hu,hq⟩ := hu
    refine ⟨(D.u⁻¹: (LocalField v)ˣ).val*u/(C.u⁻¹: (LocalField v)ˣ).val,
      div_ne_zero (mul_ne_zero (Units.ne_zero _) hu) (Units.ne_zero _),?_⟩
    rw [hb,hd,hq]
    field_simp
  exact ((local_potential_reduction hC v _ hw hy h₁).resolve_left (fun h => e (Or.inl h))).trans
    ((local_potential_reduction hC v _ hx hz h₂).resolve_left (fun h => e (Or.inr h))).symm

end SelmerRank.HigherRecord

