import SelmerRank.RepresentationDiagonal

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank

theorem standardWeight_length (scale n : ℕ) (indices : List ℕ) :
    (standardWeight scale n indices).length=n-1 := by simp [standardWeight]

theorem standardWeight_append (scale n : ℕ) (a b : List ℕ) :
    standardWeight scale n (a++b)=addWeight (standardWeight scale n a) (standardWeight scale n b) := by
  apply List.ext_getElem
  · simp [standardWeight,addWeight]
  · intro k h₁ h₂
    simp only [standardWeight,List.getElem_map,List.getElem_range,List.filter_append,List.length_append,
      addWeight,List.getElem_zipWith]
    push_cast
    ring

/-- The log of the standard diagonal entry in the simple-root basis. -/
def standardTorusLog (scale n : ℕ) (x : ℕ → ℝ) (i : Fin n) : ℝ :=
  logWeight (n-1) scale x (standardWeight scale n [i.val+1])

def standardTorusEntry (scale n : ℕ) (x : ℕ → ℝ) (i : Fin n) : ℝ :=
  Real.exp (standardTorusLog scale n x i)

def StandardTorusCompatible (scale n : ℕ) : Prop :=
    (∀ k ∈ Finset.range (n-1), ∑ i : Fin n, (standardWeight scale n [i.val+1]).getD k 0=0) ∧
    ∀ i : Fin (n-1), ∀ k ∈ Finset.range (n-1),
      (standardWeight scale n [i.val+2]).getD k 0-(standardWeight scale n [i.val+1]).getD k 0 =
        if i.val=k then (scale:ℤ) else 0

instance (scale n : ℕ) : Decidable (StandardTorusCompatible scale n) := by
  unfold StandardTorusCompatible
  infer_instance

theorem standardTorusCompatible2 : StandardTorusCompatible 4 2 := by decide
theorem standardTorusCompatible3 : StandardTorusCompatible 3 3 := by decide
theorem standardTorusCompatible4 : StandardTorusCompatible 4 4 := by decide
theorem standardTorusCompatible5 : StandardTorusCompatible 5 5 := by decide

/-- The chosen positive diagonal lies in SL and its product is one. -/
theorem standardTorus_det_one {scale n : ℕ} (hD : StandardTorusCompatible scale n)
    (x : ℕ → ℝ) : (Matrix.diagonal (standardTorusEntry scale n x)).det=1 := by
  rw [Matrix.det_diagonal]
  unfold standardTorusEntry
  rw [← Real.exp_sum]
  have h : ∑ i : Fin n, standardTorusLog scale n x i=0 := by
    unfold standardTorusLog logWeight
    rw [← Finset.sum_div,Finset.sum_comm]
    apply div_eq_zero_iff.mpr
    left
    apply Finset.sum_eq_zero
    intro k hk
    rw [← Finset.sum_mul,← Int.cast_sum,hD.1 k hk,Int.cast_zero,zero_mul]
  rw [h,Real.exp_zero]

/-- The ratio of adjacent positive diagonal entries is exactly the
simple-root parameter specified by its logarithm. -/
theorem standardTorus_adjacent_ratio {scale n : ℕ} (hD : StandardTorusCompatible scale n)
    (hscale : 0<scale) (x : ℕ → ℝ) (i : Fin (n-1)) :
    standardTorusEntry scale n x ⟨i.val+1,by omega⟩ /
      standardTorusEntry scale n x ⟨i.val,by omega⟩=Real.exp (x i.val) := by
  unfold standardTorusEntry
  rw [← Real.exp_sub]
  congr 1
  unfold standardTorusLog logWeight
  rw [← sub_div,← Finset.sum_sub_distrib]
  simp only
  rw [Finset.sum_congr rfl (fun k hk => by
    rw [← sub_mul,← Int.cast_sub,hD.2 i k hk])]
  rw [Finset.sum_eq_single i.val]
  · simp [show (scale:ℝ) ≠ 0 by positivity]
  · intro k hk hn
    simp [Ne.symm hn]
  · intro hn
    exact (hn (Finset.mem_range.mpr i.isLt)).elim

theorem standardTorusLog_list {scale n : ℕ} (x : ℕ → ℝ) (i j : Fin n) :
    logWeight (n-1) scale x (standardWeight scale n [i.val+1,j.val+1])=
      standardTorusLog scale n x i+standardTorusLog scale n x j := by
  change logWeight (n-1) scale x (standardWeight scale n ([i.val+1]++[j.val+1]))=_
  rw [standardWeight_append,logWeight_add (r:=n-1) (scale:=scale) x
    (standardWeight_length scale n [i.val+1]) (standardWeight_length scale n [j.val+1])]
  rfl

theorem standardTorusLog_triple {scale n : ℕ} (x : ℕ → ℝ) (i j k : Fin n) :
    logWeight (n-1) scale x (standardWeight scale n [i.val+1,j.val+1,k.val+1])=
      standardTorusLog scale n x i+standardTorusLog scale n x j+standardTorusLog scale n x k := by
  change logWeight (n-1) scale x (standardWeight scale n ([i.val+1,j.val+1]++[k.val+1]))=_
  rw [standardWeight_append,logWeight_add (r:=n-1) (scale:=scale) x
    (standardWeight_length scale n [i.val+1,j.val+1]) (standardWeight_length scale n [k.val+1]),
    standardTorusLog_list]
  rfl

/-- Concatenation of tensor-factor weights splits their logarithmic
evaluation into the two blocks of simple roots. -/
theorem logWeight_append {r₁ r₂ scale : ℕ} (x : ℕ → ℝ) (a b : List ℤ)
    (ha : a.length=r₁) :
    logWeight (r₁+r₂) scale x (a++b) =
      logWeight r₁ scale x a+logWeight r₂ scale (fun k => x (r₁+k)) b := by
  unfold logWeight
  rw [Finset.sum_range_add,← add_div]
  congr 1
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [List.getD_append _ _ _ _ (ha ▸ Finset.mem_range.mp hk)]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [List.getD_append_right _ _ _ _ (by rw [ha]; omega),ha,Nat.add_sub_cancel_left]

end SelmerRank
