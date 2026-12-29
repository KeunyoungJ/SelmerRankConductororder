import SelmerRank.RepresentationRecordHaar
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open scoped Classical NumberField BigOperators ENNReal
open MeasureTheory Filter

namespace SelmerRank

def recordDifference {ι : Type} (f : Finset ι → ℝ) (T : Finset ι) : ℝ :=
  ∑ J ∈ T.powerset, (-1:ℝ)^(T\J).card * f J

theorem recordDifference_insert {ι : Type} (f : Finset ι → ℝ)
    (T : Finset ι) (a : ι) (ha : a ∉ T) :
    recordDifference f (insert a T)=
      recordDifference (fun J=>f (insert a J)) T-recordDifference f T := by
  unfold recordDifference
  rw [Finset.sum_powerset_insert ha]
  have h₁ : ∑ J ∈ T.powerset, (-1:ℝ)^((insert a T)\J).card*f J =
      -(∑ J ∈ T.powerset, (-1:ℝ)^(T\J).card*f J) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro J hJ
    have hj : a ∉ J := fun h => ha (Finset.mem_powerset.mp hJ h)
    have he : (insert a T)\J=insert a (T\J) := by ext x; simp; aesop
    rw [he,Finset.card_insert_of_notMem (fun h=>ha (Finset.mem_sdiff.mp h).1),pow_succ]
    ring
  have h₂ : ∑ J ∈ T.powerset, (-1:ℝ)^((insert a T)\(insert a J)).card*f (insert a J) =
      ∑ J ∈ T.powerset, (-1:ℝ)^(T\J).card*f (insert a J) := by
    apply Finset.sum_congr rfl
    intro J _
    have he : (insert a T)\(insert a J)=T\J := by ext x; simp; aesop
    rw [he]
  rw [h₁,h₂]
  ring

theorem recordDifference_exact {ι : Type} (A : Finset ι) (f : Finset ι→ℝ) :
    ∑ T ∈ A.powerset, recordDifference f T=f A := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [recordDifference]
  | insert a A ha ih =>
    rw [Finset.sum_powerset_insert ha,ih]
    have h : ∑ T ∈ A.powerset, recordDifference f (insert a T) =
        ∑ T ∈ A.powerset, (recordDifference (fun J=>f (insert a J)) T-recordDifference f T) := by
      apply Finset.sum_congr rfl
      intro T hT
      exact recordDifference_insert f T a (fun h=>ha (Finset.mem_powerset.mp hT h))
    rw [h,Finset.sum_sub_distrib,ih,ih]
    ring

theorem recordDifference_abs {ι : Type} (f : Finset ι→ℝ) (T : Finset ι)
    (hf : ∀ J ⊆ T, |f J|≤1) :
    |recordDifference f T|≤(2:ℝ)^T.card := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [←show (∑ J ∈ T.powerset,(1:ℝ))=(2:ℝ)^T.card by simp [Finset.card_powerset]]
  apply Finset.sum_le_sum
  intro J hJ
  simpa [abs_mul,abs_pow] using hf J (Finset.mem_powerset.mp hJ)

end SelmerRank
