import SelmerRank.HigherHilbertIndex
import SelmerRank.QuarticLocalFieldHaar
import SelmerRank.HigherHilbertExtension

/-! The local index conditions reduce to the nonsplit case at the
places above six. The remaining global condition is reciprocity. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open SelmerRank.CubicNormIndex
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

theorem hilbert_split_index {F : Type} [Field F] [CharZero F] (d : Fˣ)
    (r : F) (hr : r^2 = d.val) : (quadraticNorms d).index ∣ 2 := by
  have hn : r ≠ 0 := fun e => d.ne_zero (by rw [←hr,e]; simp)
  rw [Subgroup.index_dvd_two_iff]
  refine ⟨1,fun a => Or.inr ⟨(a.val+1)/2,(1-a.val)/(2*r),?_⟩⟩
  rw [←hr]
  field_simp
  ring

theorem hilbert_wild_index (v : FinitePrime K) (d : Kˣ)
    (h : ∀ r : LocalField v, r^2 ≠ (finiteUnitsMap v d).val)
    (σ : QuadraticField (finiteUnitsMap v d) h ≃ₐ[LocalField v] QuadraticField (finiteUnitsMap v d) h)
    (hσ : σ ≠ 1)
    (P : Subgroup (QuadraticField (finiteUnitsMap v d) h)ˣ)
    (hP : P.index ≠ 0)
    (hn : P.map (hilbertNorm _ h σ) ≤ P ⊓ (hilbertDiff _ h σ).ker)
    (hd : P.map (hilbertDiff _ h σ) ≤ P ⊓ (hilbertNorm _ h σ).ker)
    (hr : unitIndex P (hilbertNorm _ h σ) (hilbertDiff _ h σ) =
      2 * unitIndex P (hilbertDiff _ h σ) (hilbertNorm _ h σ)) :
    (quadraticNorms (finiteUnitsMap v d)).index ∣ 2 := by
  rw [hilbert_norm_index _ h σ hσ,hilbert_index_transfer P hP _ _
    (hilbert_norm_fixed _ h σ hσ) (hilbert_norm_kernel _ h σ hσ) hn hd hr]

theorem hilbert_tame_index (v : FinitePrime K) (d : Kˣ) (hv : (6:𝓞 K) ∉ v.asIdeal) :
    (quadraticNorms (finiteUnitsMap v d)).index ∣ 2 := by
  by_cases h : (2:ℤ) ∣ ordPrime K v d
  · exact hilbert_even_index v hv d h
  · exact hilbert_odd_index v hv d h

def HilbertWildInput (K : Type) [Field K] [NumberField K] : Prop :=
  (∀ (v : FinitePrime K) (d : Kˣ), (6:𝓞 K) ∈ v.asIdeal →
    (∀ r : LocalField v, r^2 ≠ (finiteUnitsMap v d).val) →
    (quadraticNorms (finiteUnitsMap v d)).index ∣ 2) ∧
  (∀ d a : Kˣ, (∑ᶠ v : FinitePrime K, finiteHilbertBit v d a) +
    ∑ w : NumberField.InfinitePlace K, archHilbertBit w d a = 0)

theorem hilbert_of_wild (h : HilbertWildInput K) : HilbertInput K := by
  refine ⟨?_,hilbert_arch_index,fun v d hv => hilbert_tame_ramified v hv d,h.2⟩
  intro v d
  by_cases hv : (6:𝓞 K) ∈ v.asIdeal
  · by_cases he : ∀ r : LocalField v, r^2 ≠ (finiteUnitsMap v d).val
    · exact h.1 v d hv he
    · obtain ⟨r,hr⟩ := not_forall.mp he
      exact hilbert_split_index _ r (not_not.mp hr)
  · exact hilbert_tame_index v d hv
end SelmerRank.HigherRecord

