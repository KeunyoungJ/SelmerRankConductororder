import SelmerRank.QuarticNormalizedCongruence
import SelmerRank.QuarticPrecision
import SelmerRank.QuarticRootFieldRamification

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem quarticPlaceContent_congruent (c : ℕ) (f h : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) (hh : h.IsLocalIntegral v)
    (hdf : f.discInvariant≠0) (hdh : h.discInvariant≠0) (j : ℕ)
    (hA : 6*(c+1)+localNatOrder v 48≤j) (hB : 6*(c+1)+localNatOrder v 1728≤j)
    (he : f.LocalCongruent v h j) :
    (localValuation v f.normalizedA≤1 ∧ localValuation v f.normalizedB≤1 ∧ quarticPlaceContent v f=c) ↔
    (localValuation v h.normalizedA≤1 ∧ localValuation v h.normalizedB≤1 ∧ quarticPlaceContent v h=c) := by
  obtain ⟨hI,hJ⟩ := quarticCongruent_normalized v f h hf hh j (6*(c+1)) hA hB he
  have hi (k : ℕ) (hk : k≤6*(c+1)) :=
    localValuation_le_iff_of_close v f.normalizedA h.normalizedA (residueThreshold k) (hI.trans (residueThreshold_antitone hk))
  have hj (k : ℕ) (hk : k≤6*(c+1)) :=
    localValuation_le_iff_of_close v f.normalizedB h.normalizedB (residueThreshold k) (hJ.trans (residueThreshold_antitone hk))
  rw [quarticPlaceContent_thresholds v c (by positivity) f hdf,quarticPlaceContent_thresholds v c (by positivity) h hdh]
  have hi₀ := hi (4*c) (by omega)
  have hj₀ := hj (6*c) (by omega)
  have hi₁ := hi (4*(c+1)) (by omega)
  have hj₁ := hj (6*(c+1)) le_rfl
  simp only [residueThreshold,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at hi₀ hj₀ hi₁ hj₁
  rw [hi₀,hj₀,hi₁,hj₁]

end SelmerRank
