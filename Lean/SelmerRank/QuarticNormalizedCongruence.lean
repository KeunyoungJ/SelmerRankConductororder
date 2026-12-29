import SelmerRank.QuarticInvariantCongruence
import SelmerRank.QuarticPrecision
import SelmerRank.QuarticRootFieldRamification

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option Elab.async false
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localNatOrder_natCast_val (n : ℕ) (hn : n≠0) :
    localValuation v (n:LocalField v)=residueThreshold (localNatOrder v (n:LocalIntegers v)) := by
  have he := localNatOrder_val v (n:LocalIntegers v) (localNatCast_ne_zero v hn)
  change localValuation v ((LocalIntegers v).subtype (n:LocalIntegers v))=_ at he
  rw [map_natCast] at he
  exact he

theorem quarticCongruent_normalized (f h : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) (hh : h.IsLocalIntegral v) (j n : ℕ)
    (hA : n+localNatOrder v 48≤j) (hB : n+localNatOrder v 1728≤j)
    (he : f.LocalCongruent v h j) :
    localValuation v (f.normalizedA-h.normalizedA)≤residueThreshold n ∧
      localValuation v (f.normalizedB-h.normalizedB)≤residueThreshold n := by
  obtain ⟨hI,hJ⟩ := quarticCongruent_IJ v f h hf hh j he
  have h₄₈ : localValuation v (48:LocalField v)=residueThreshold (localNatOrder v 48) :=
    localNatOrder_natCast_val v 48 (by decide)
  have h₁₇₂₈ : localValuation v (1728:LocalField v)=residueThreshold (localNatOrder v 1728) :=
    localNatOrder_natCast_val v 1728 (by decide)
  constructor
  · unfold BinaryQuartic.normalizedA
    rw [←sub_div,show -f.I-(-h.I)= -(f.I-h.I) by ring,map_div₀,Valuation.map_neg,h₄₈,
      div_le_iff₀ (zero_lt_iff.mpr WithZero.exp_ne_zero),residueThreshold_mul]
    exact hI.trans (residueThreshold_antitone hA)
  · unfold BinaryQuartic.normalizedB
    rw [←sub_div,show -f.J-(-h.J)= -(f.J-h.J) by ring,map_div₀,Valuation.map_neg,h₁₇₂₈,
      div_le_iff₀ (zero_lt_iff.mpr WithZero.exp_ne_zero),residueThreshold_mul]
    exact hJ.trans (residueThreshold_antitone hB)


end SelmerRank
