import SelmerRank.SpecialLinearChart

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical

namespace SelmerRank
variable {s : ℕ} {R : Type} [CommRing R]

/-- The chart's off-diagonal and conjugate-transvection directions
are linearly independent over the coefficient ring. -/
theorem slChartTangent_independent :
    LinearIndependent R (slChartTangent (R:=R) (s:=s)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have h (u v : Fin (s+1)) :
      (∑ i,c i * slChartTangent (R:=R) i u v)=0 := by
    have he := congrArg (fun M : Matrix (Fin (s+1)) (Fin (s+1)) R=>M u v) hc
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] using he
  have hdiag (j : {i : Fin (s+1) // i≠0}) : c (Sum.inr j)=0 := by
    have he := h j.val j.val
    rw [Fintype.sum_sum_type] at he
    have hoff : (∑ i : {p : Fin (s+1)×Fin (s+1) // p.1≠p.2},
        c (Sum.inl i)*slChartTangent (Sum.inl i) j.val j.val)=0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi : ¬(i.val.1=j.val ∧ i.val.2=j.val) := fun hh=>i.property (hh.1.trans hh.2.symm)
      simp [slChartTangent,hi]
    rw [hoff,zero_add,Finset.sum_eq_single j] at he
    · simpa [slChartTangent,Matrix.single_apply,j.property,Ne.symm j.property] using he
    · intro i _ hi
      have hne : i.val≠j.val := fun he=>hi (Subtype.ext he)
      simp [slChartTangent,Ne.symm j.property,hne]
    · simp
  have hoff (j : {p : Fin (s+1)×Fin (s+1) // p.1≠p.2}) : c (Sum.inl j)=0 := by
    have he := h j.val.1 j.val.2
    rw [Fintype.sum_sum_type] at he
    simp only [hdiag,zero_mul,Finset.sum_const_zero,add_zero] at he
    rw [Finset.sum_eq_single j] at he
    · simpa [slChartTangent,Matrix.single_apply] using he
    · intro i _ hi
      have hne : ¬(i.val.1=j.val.1 ∧ i.val.2=j.val.2) :=
        fun he=>hi (Subtype.ext (Prod.ext he.1 he.2))
      simp [slChartTangent,hne]
    · simp
  cases j with
  | inl p => exact hoff p
  | inr p => exact hdiag p

end SelmerRank
