import SelmerRank.SpacingSeries
import Conductor.GraphSections

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical

namespace SelmerRank

open Conductor.Diagonal Conductor.Diagonal.Graph

variable {K : Type} [Field K] {n : ℕ} [NeZero n]

abbrev tupleNorm {ι : Type} (a : AbsoluteValue K ℝ) (x : ι → K) : ℝ :=
  ⨆ i, a (x i)

theorem tupleNorm_pos {ι : Type} [Finite ι] (a : AbsoluteValue K ℝ) {x : ι → K}
    (hx : x ≠ 0) : 0 < tupleNorm a x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact (a.pos (show x i ≠ 0 from hi)).trans_le (le_ciSup (Finite.bddAbove_range (fun j => a (x j))) i)

def projectiveNormFactor (a : AbsoluteValue K ℝ) (u : K) : ℝ := max (a u) 1

theorem projectiveNormFactor_one_le (a : AbsoluteValue K ℝ) (u : K) :
    1 ≤ projectiveNormFactor a u := le_max_right _ _

theorem projectiveNormFactor_pos (a : AbsoluteValue K ℝ) (u : K) :
    0 < projectiveNormFactor a u := zero_lt_one.trans_le (projectiveNormFactor_one_le _ _)

def productNorm (a : AbsoluteValue K ℝ) (x : Fin n → K) : ℝ :=
  ∏ i, projectiveNormFactor a (x i)

abbrev localSectionNorm {ι : Type} (a : AbsoluteValue K ℝ) (s : ι → Finset (Fin n))
    (u : ι → K) (x : Fin n → K) : ℝ :=
  ⨆ j, a (u j) / ∏ i ∈ s j, projectiveNormFactor a (x i)

omit [NeZero n] in
theorem productNorm_pos (a : AbsoluteValue K ℝ) (x : Fin n → K) :
    0 < productNorm a x := Finset.prod_pos fun _ _ => projectiveNormFactor_pos _ _

omit [NeZero n] in
/-- Each padded line or minor has local sup-norm equal to the base norm
times the largest normalized value. The argument works at every absolute value. -/
theorem sections_tupleNorm {ι : Type} [Fintype ι] [Nonempty ι]
    (a : AbsoluteValue K ℝ) (s : ι → Finset (Fin n)) (u : ι → K) (x : Fin n → K) :
    tupleNorm a (sections s u x) = productNorm a x * localSectionNorm a s u x := by
  have hprod (j : ι) : a (u j) * (∏ i ∈ Finset.univ \ s j, projectiveNormFactor a (x i)) =
      productNorm a x * (a (u j) / ∏ i ∈ s j, projectiveNormFactor a (x i)) := by
    unfold productNorm
    rw [← Finset.prod_sdiff (Finset.subset_univ (s j))]
    have hne := (Finset.prod_pos (fun i (_ : i ∈ s j) => projectiveNormFactor_pos a (x i))).ne'
    field_simp
  apply le_antisymm
  · apply ciSup_le
    intro j
    rw [sections,map_mul,map_prod]
    calc
      _ ≤ a (u j.1) * ∏ i ∈ Finset.univ \ s j.1, projectiveNormFactor a (x i) := by
        apply mul_le_mul_of_nonneg_left _ (a.nonneg _)
        apply Finset.prod_le_prod₀ (fun i _ => a.nonneg _)
        intro i _
        split <;> simp [projectiveNormFactor]
      _ = _ := hprod j.1
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range (fun j => a (u j) / ∏ i ∈ s j, projectiveNormFactor a (x i))) j.1)
        (productNorm_pos _ _).le
  · obtain ⟨j,hj⟩ := Finite.exists_max
      (fun j => a (u j) / ∏ i ∈ s j, projectiveNormFactor a (x i))
    have hmax : localSectionNorm a s u x = a (u j) / ∏ i ∈ s j, projectiveNormFactor a (x i) :=
      le_antisymm (ciSup_le hj) (le_ciSup (Finite.bddAbove_range (fun j => a (u j) / ∏ i ∈ s j, projectiveNormFactor a (x i))) j)
    let b (i : Fin n) : Bool := decide (1 ≤ a (x i))
    have hb (i : Fin n) : a (if b i then x i else 1) = projectiveNormFactor a (x i) := by
      by_cases h : 1 ≤ a (x i)
      · simp [b,h,projectiveNormFactor]
      · simp [b,h,projectiveNormFactor,max_eq_right (le_of_not_ge h)]
    rw [hmax,← hprod j]
    have h := le_ciSup (Finite.bddAbove_range (fun jc => a (sections s u x jc))) (j,b)
    rw [sections,map_mul,map_prod] at h
    simp only [hb] at h
    exact h

abbrev localLineRatio (a : AbsoluteValue K ℝ) (x u : Fin n → K) : ℝ :=
  ⨆ i, a (u i) / projectiveNormFactor a (x i)

abbrev localMinorRatio (a : AbsoluteValue K ℝ) (x : Fin n → K) : ℝ :=
  ⨆ ij : Fin n × Fin n, a (x ij.1-x ij.2) /
    (projectiveNormFactor a (x ij.1) * projectiveNormFactor a (x ij.2))

theorem lines_tupleNorm (a : AbsoluteValue K ℝ) (x u : Fin n → K) :
    tupleNorm a (lines x u) = productNorm a x * localLineRatio a x u := by
  simpa [lines,localSectionNorm,localLineRatio] using
    sections_tupleNorm a (fun i : Fin n => {i}) u x

theorem minors_tupleNorm (a : AbsoluteValue K ℝ) (x : Fin n → K) :
    tupleNorm a (minors x) = productNorm a x * localMinorRatio a x := by
  rw [minors,sections_tupleNorm]
  congr 1
  unfold localSectionNorm localMinorRatio
  apply congrArg iSup
  funext ij
  by_cases he : ij.1 = ij.2
  · simp [he]
  · rw [Finset.prod_pair he]

def localMarkedRatio (a : AbsoluteValue K ℝ) (x : Fin n → K) : ℝ :=
  localLineRatio a x x * localLineRatio a x 1 * localLineRatio a x (fun i => x i-1)

def localExceptionalFactor (a : AbsoluteValue K ℝ) (x : Fin n → K) : ℝ :=
  localMarkedRatio a x / localMinorRatio a x

omit [NeZero n] in
theorem localLineRatio_pos (a : AbsoluteValue K ℝ) (x u : Fin n → K)
    (hu : ∃ i, u i ≠ 0) : 0 < localLineRatio a x u := by
  obtain ⟨i,hi⟩ := hu
  exact (div_pos (a.pos hi) (projectiveNormFactor_pos _ _)).trans_le
    (le_ciSup (Finite.bddAbove_range (fun j => a (u j) / projectiveNormFactor a (x j))) i)

omit [NeZero n] in
theorem localMinorRatio_pos (a : AbsoluteValue K ℝ) (x : Fin n → K)
    (hx : ∃ i j, x i ≠ x j) : 0 < localMinorRatio a x := by
  obtain ⟨i,j,hij⟩ := hx
  exact (div_pos (a.pos (sub_ne_zero.mpr hij)) (mul_pos (projectiveNormFactor_pos _ _) (projectiveNormFactor_pos _ _))).trans_le
    (le_ciSup (Finite.bddAbove_range (fun ij : Fin n × Fin n => a (x ij.1-x ij.2) /
      (projectiveNormFactor a (x ij.1)*projectiveNormFactor a (x ij.2)))) (i,j))

theorem localExceptionalFactor_pos (a : AbsoluteValue K ℝ) (x : Fin n → K)
    (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1) (hne : ∃ i j, x i ≠ x j) :
    0 < localExceptionalFactor a x := by
  unfold localExceptionalFactor localMarkedRatio
  exact div_pos (mul_pos (mul_pos (localLineRatio_pos _ _ _ ⟨0,(hx 0).1⟩)
    (localLineRatio_pos _ _ _ ⟨0,one_ne_zero⟩))
    (localLineRatio_pos _ _ _ ⟨0,sub_ne_zero.mpr (hx 0).2⟩)) (localMinorRatio_pos _ _ hne)

theorem directions_norm_relation (a : AbsoluteValue K ℝ) (x : Fin n → K)
    (hx : ∃ i j, x i ≠ x j) :
    localExceptionalFactor a x =
      (tupleNorm a (lines x x) * tupleNorm a (lines x 1) * tupleNorm a (lines x (fun i => x i-1))) /
        (productNorm a x ^ 2 * tupleNorm a (minors x)) := by
  rw [lines_tupleNorm,lines_tupleNorm,lines_tupleNorm,minors_tupleNorm]
  unfold localExceptionalFactor localMarkedRatio
  field_simp [(productNorm_pos a x).ne',(localMinorRatio_pos a x hx).ne']

end SelmerRank
