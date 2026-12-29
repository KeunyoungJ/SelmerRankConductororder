import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal BigOperators

namespace SelmerRank
variable {X I : Type} [MeasurableSpace X] [Fintype I]

/-- For a finite measurable cover of constant multiplicity, the summed
measures of the pieces are the total multiplicity times the measure of
the union. Overlaps are counted pointwise. -/
theorem finiteCoverMultiplicity (μ : Measure X) (A : I→Set X)
    (B : Set X) (hA : ∀ i,MeasurableSet (A i)) (hB : MeasurableSet B)
    (hsub : ∀ i,A i⊆B) (m : ℕ)
    (hm : ∀ x∈B,Nat.card {i : I // x∈A i}=m) :
    (∑ i,μ (A i))=(m:ℝ≥0∞)*μ B := by
  let g (i : I) := (A i).indicator (fun _ : X=>(1:ℝ≥0∞))
  have hg (i : I) : Measurable (g i) := measurable_const.indicator (hA i)
  have hI (i : I) : ∫⁻ x,g i x ∂μ=μ (A i) := by
    change (∫⁻ x,(A i).indicator (fun _ : X=>(1:ℝ≥0∞)) x ∂μ)=_
    rw [lintegral_indicator_const (hA i),one_mul]
  have he (x : X) : (∑ i,g i x)=B.indicator (fun _=>(m:ℝ≥0∞)) x := by
    by_cases hx : x∈B
    · rw [Set.indicator_of_mem hx]
      rw [show (∑ i,g i x)=∑ i : I,if x∈A i then (1:ℝ≥0∞) else 0 by
        simp [g,Set.indicator_apply]]
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun i : I=>x∈A i)).card=Nat.card {i : I // x∈A i} := by
        rw [Nat.card_eq_fintype_card,Fintype.card_of_subtype]
        intro i
        simp
      rw [hcard,hm x hx]
    · rw [Set.indicator_of_notMem hx]
      apply Finset.sum_eq_zero
      intro i _
      exact Set.indicator_of_notMem (fun h=>hx (hsub i h)) _
  calc
    (∑ i,μ (A i))=∑ i,∫⁻ x,g i x ∂μ := Finset.sum_congr rfl (fun i _=>(hI i).symm)
    _ = ∫⁻ x,∑ i,g i x ∂μ := (lintegral_finsetSum _ (fun i _=>hg i)).symm
    _ = _ := by rw [lintegral_congr he,lintegral_indicator_const hB]

end SelmerRank
