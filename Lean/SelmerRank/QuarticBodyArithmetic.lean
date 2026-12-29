import SelmerRank.QuarticBodySample

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


theorem arithmeticOrbitShell_body (hC : LocalConductorInput K)
    (hm : HasseMinkowskiTernaryInput K)
    (hfin : ∀ E : IsoClass K, Finite (SelmerClasses (shortCurve E.out) 2))
    (U : ℝ → IsoClass K → ℝ) (c : ClassGroup (𝓞 K)) (X Z : ℝ) (hZ : 0 < Z)
    (F : QuarticAdelicClass K → Set (QuarticArchGroup K))
    (hF : ∀ q, IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K)) :
    let a := chosenContent c
    let T := quarticBodySample hC a X Z
    arithmeticOrbitShell hC U c X Z =
      (quarticBodyAverage a Z hZ F T (U X ∘ pairClass)).toReal -
        (quarticBodyAverage a Z hZ F T ((-U X) ∘ pairClass)).toReal := by
  intro a T
  have hf (p : Pair K) (_ : p ∈ T) : Finite (SolubleOrbits p) := by
    let : Finite (SelmerClasses (shortCurve (pairClass p).out) 2) := hfin (pairClass p)
    exact (orbitCount_eq p hm).1
  have ht (p : Pair K) (hp : p ∈ T) :
      contentIdeal p = (a.val : NFFractionalIdeal K) ∧ quarticShellSlice a Z (archPairOf p) := by
    have h := (quarticBodySample_mem hC a X Z p).mp hp
    exact ⟨h.1,h.2.1⟩
  have hnn (p : T) : 0 ≤ arithmeticOrbitCount p.val := by
    let : Finite (SolubleOrbits p.val) := hf _ p.property
    have h := (quarticBodySample_mem hC a X Z p.val).mp p.property
    rw [arithmeticOrbitCount_eq p.val (fun v => by
      rw [←contentIdeal_count,h.1]
      exact contentAt_nonneg a v) h.2.2.2]
    positivity
  have e (u : Pair K → ℝ) :
      (quarticBodyAverage a Z hZ F T u).toReal =
        ∑ p : T, (ENNReal.ofReal (u p.val)).toReal * arithmeticOrbitCount p.val := by
    rw [quarticBodyAverage_eq a Z hZ F hF T u hf ht,tsum_fintype,
      ENNReal.toReal_sum (fun p _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun p _ => by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hnn p)]
  rw [e,e,←Finset.sum_sub_distrib,quarticBodySample_sum hC X Z hZ]
  rw [Finset.sum_subtype T (fun _ => Iff.rfl)]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Function.comp_apply,Pi.neg_apply,←sub_mul]
  rw [ENNReal.toReal_ofReal',ENNReal.toReal_ofReal']
  rcases le_total 0 (U X (pairClass p.val)) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

end SelmerRank.QuarticPoint
