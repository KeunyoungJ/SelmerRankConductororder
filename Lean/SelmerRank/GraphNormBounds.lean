import SelmerRank.GraphNorms

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank

variable {K : Type} [Field K] {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem lineRatio_le_max (a : AbsoluteValue K ℝ) (x u : Fin n → K) (i : Fin n) :
    a (u i) / projectiveNormFactor a (x i) ≤ localLineRatio a x u :=
  le_ciSup (Finite.bddAbove_range (fun j => a (u j)/projectiveNormFactor a (x j))) i

omit [NeZero n] in
theorem minorRatio_le_max (a : AbsoluteValue K ℝ) (x : Fin n → K) (i j : Fin n) :
    a (x i-x j)/(projectiveNormFactor a (x i)*projectiveNormFactor a (x j)) ≤ localMinorRatio a x :=
  le_ciSup (Finite.bddAbove_range (fun ij : Fin n × Fin n =>
    a (x ij.1-x ij.2)/(projectiveNormFactor a (x ij.1)*projectiveNormFactor a (x ij.2)))) (i,j)

theorem minor_le_two_lines (a : AbsoluteValue K ℝ) (x : Fin n → K) (c : K) :
    localMinorRatio a x ≤ 2*localLineRatio a x (fun i => x i-c)*localLineRatio a x 1 := by
  let L := localLineRatio a x (fun i => x i-c)
  let I := localLineRatio a x (1:Fin n → K)
  have hL : 0 ≤ L := (div_nonneg (a.nonneg _) (projectiveNormFactor_pos _ _).le).trans
    (lineRatio_le_max a x (fun i => x i-c) 0)
  have hI : 0 ≤ I := (localLineRatio_pos a x 1 ⟨0,one_ne_zero⟩).le
  apply ciSup_le
  intro ij
  obtain ⟨i,j⟩ := ij
  let M := projectiveNormFactor a (x i)
  let N := projectiveNormFactor a (x j)
  have hM := projectiveNormFactor_pos a (x i)
  have hN := projectiveNormFactor_pos a (x j)
  have hh := a.sub_le (x i) c (x j)
  rw [show c-x j = -(x j-c) by ring,a.map_neg] at hh
  have hi : a (x i-c)/M ≤ L := lineRatio_le_max a x (fun j => x j-c) i
  have hj : a (x j-c)/N ≤ L := lineRatio_le_max a x (fun j => x j-c) j
  have hMi : 1/M ≤ I := by simpa using lineRatio_le_max a x 1 i
  have hNj : 1/N ≤ I := by simpa using lineRatio_le_max a x 1 j
  change a (x i-x j)/(M*N) ≤ 2*L*I
  calc
    _ ≤ (a (x i-c)+a (x j-c))/(M*N) := div_le_div_of_nonneg_right hh (mul_pos hM hN).le
    _ = (a (x i-c)/M)*(1/N)+(a (x j-c)/N)*(1/M) := by field_simp
    _ ≤ _ := by
      have h₁ := mul_le_mul hi hNj (by positivity : 0 ≤ 1/N) hL
      have h₂ := mul_le_mul hj hMi (by positivity : 0 ≤ 1/M) hL
      nlinarith

theorem minor_le_lines_nonarch (a : AbsoluteValue K ℝ) (ha : IsNonarchimedean a)
    (x : Fin n → K) (c : K) :
    localMinorRatio a x ≤ localLineRatio a x (fun i => x i-c)*localLineRatio a x 1 := by
  let L := localLineRatio a x (fun i => x i-c)
  let I := localLineRatio a x (1:Fin n → K)
  have hL : 0 ≤ L := (div_nonneg (a.nonneg _) (projectiveNormFactor_pos _ _).le).trans
    (lineRatio_le_max a x (fun i => x i-c) 0)
  have hI : 0 ≤ I := (localLineRatio_pos a x 1 ⟨0,one_ne_zero⟩).le
  apply ciSup_le
  intro ij
  obtain ⟨i,j⟩ := ij
  let M := projectiveNormFactor a (x i)
  let N := projectiveNormFactor a (x j)
  have hM := projectiveNormFactor_pos a (x i)
  have hN := projectiveNormFactor_pos a (x j)
  have hh := ha (x i-c) (-(x j-c))
  rw [show (x i-c)+ -(x j-c) = x i-x j by ring,a.map_neg] at hh
  have hi : a (x i-c)/M ≤ L := lineRatio_le_max a x (fun j => x j-c) i
  have hj : a (x j-c)/N ≤ L := lineRatio_le_max a x (fun j => x j-c) j
  have hMi : 1/M ≤ I := by simpa using lineRatio_le_max a x 1 i
  have hNj : 1/N ≤ I := by simpa using lineRatio_le_max a x 1 j
  change a (x i-x j)/(M*N) ≤ L*I
  calc
    _ ≤ max (a (x i-c)) (a (x j-c))/(M*N) := div_le_div_of_nonneg_right hh (mul_pos hM hN).le
    _ = max ((a (x i-c)/M)*(1/N)) ((a (x j-c)/N)*(1/M)) := by
      rw [← max_div_div_right (mul_pos hM hN).le]
      congr 1 <;> dsimp [M,N] <;> field_simp
    _ ≤ _ := max_le (mul_le_mul hi hNj (by positivity) hL)
      (mul_le_mul hj hMi (by positivity) hL)

theorem zero_one_lines_add_ge_one (a : AbsoluteValue K ℝ) (x : Fin n → K) :
    1 ≤ localLineRatio a x x + localLineRatio a x (fun i => x i-1) := by
  have h₀ := lineRatio_le_max a x x 0
  have h₁ := lineRatio_le_max a x (fun i => x i-1) 0
  have hnon : 0 ≤ localLineRatio a x (fun i => x i-1) :=
    (div_nonneg (a.nonneg _) (projectiveNormFactor_pos _ _).le).trans h₁
  by_cases h : 1 ≤ a (x 0)
  · rw [projectiveNormFactor,max_eq_left h,div_self (zero_lt_one.trans_le h).ne'] at h₀
    linarith
  · have he := a.sub_le 1 (x 0) 0
    rw [sub_zero,sub_zero,map_one,show 1-x 0 = -(x 0-1) by ring,a.map_neg] at he
    rw [projectiveNormFactor,max_eq_right (le_of_not_ge h),div_one] at h₀ h₁
    linarith

theorem zero_one_lines_max_ge_one (a : AbsoluteValue K ℝ) (ha : IsNonarchimedean a)
    (x : Fin n → K) :
    1 ≤ max (localLineRatio a x x) (localLineRatio a x (fun i => x i-1)) := by
  have h₀ := lineRatio_le_max a x x 0
  have h₁ := lineRatio_le_max a x (fun i => x i-1) 0
  by_cases h : 1 ≤ a (x 0)
  · rw [projectiveNormFactor,max_eq_left h,div_self (zero_lt_one.trans_le h).ne'] at h₀
    exact h₀.trans (le_max_left _ _)
  · have he := ha (x 0) (-(x 0-1))
    rw [show x 0 + -(x 0-1) = 1 by ring,map_one,a.map_neg] at he
    rw [projectiveNormFactor,max_eq_right (le_of_not_ge h),div_one] at h₀ h₁
    exact he.trans (max_le_max h₀ h₁)

theorem minor_le_marked_arch (a : AbsoluteValue K ℝ) (x : Fin n → K)
    (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1) :
    localMinorRatio a x ≤ 4*localMarkedRatio a x := by
  let U := localLineRatio a x x
  let V := localLineRatio a x 1
  let T := localLineRatio a x (fun i => x i-1)
  have hu : 0 < U := localLineRatio_pos _ _ _ ⟨0,(hx 0).1⟩
  have hv : 0 < V := localLineRatio_pos _ _ _ ⟨0,one_ne_zero⟩
  have ht : 0 < T := localLineRatio_pos _ _ _ ⟨0,sub_ne_zero.mpr (hx 0).2⟩
  have h₀ : localMinorRatio a x ≤ 2*U*V := by simpa [U,V] using minor_le_two_lines a x 0
  have h₁ : localMinorRatio a x ≤ 2*T*V := minor_le_two_lines a x 1
  have h := zero_one_lines_add_ge_one a x
  change 1 ≤ U+T at h
  change _ ≤ 4*(U*V*T)
  by_cases hh : 1/2 ≤ T
  · exact h₀.trans (by nlinarith [mul_nonneg (mul_pos hu hv).le (show 0 ≤ 2*T-1 by linarith)])
  · exact h₁.trans (by nlinarith [mul_nonneg (mul_pos ht hv).le (show 0 ≤ 2*U-1 by linarith)])

theorem minor_le_marked_nonarch (a : AbsoluteValue K ℝ) (ha : IsNonarchimedean a)
    (x : Fin n → K) (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1) :
    localMinorRatio a x ≤ localMarkedRatio a x := by
  let U := localLineRatio a x x
  let V := localLineRatio a x 1
  let T := localLineRatio a x (fun i => x i-1)
  have hu : 0 < U := localLineRatio_pos _ _ _ ⟨0,(hx 0).1⟩
  have hv : 0 < V := localLineRatio_pos _ _ _ ⟨0,one_ne_zero⟩
  have ht : 0 < T := localLineRatio_pos _ _ _ ⟨0,sub_ne_zero.mpr (hx 0).2⟩
  have h₀ : localMinorRatio a x ≤ U*V := by simpa [U,V] using minor_le_lines_nonarch a ha x 0
  have h₁ : localMinorRatio a x ≤ T*V := minor_le_lines_nonarch a ha x 1
  have h := zero_one_lines_max_ge_one a ha x
  change 1 ≤ max U T at h
  change _ ≤ U*V*T
  rcases le_max_iff.mp h with h | h
  · calc
      _ ≤ T*V := h₁
      _ ≤ U*(T*V) := le_mul_of_one_le_left (by positivity) h
      _ = _ := by ring
  · exact h₀.trans (le_mul_of_one_le_right (by positivity) h)

theorem exceptionalFactor_arch_ge (a : AbsoluteValue K ℝ) (x : Fin n → K)
    (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1) (hne : ∃ i j, x i ≠ x j) :
    1/4 ≤ localExceptionalFactor a x := by
  rw [localExceptionalFactor,le_div_iff₀ (localMinorRatio_pos _ _ hne)]
  linarith [minor_le_marked_arch a x hx]

theorem exceptionalFactor_nonarch_ge (a : AbsoluteValue K ℝ) (ha : IsNonarchimedean a)
    (x : Fin n → K) (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1) (hne : ∃ i j, x i ≠ x j) :
    1 ≤ localExceptionalFactor a x := by
  rw [localExceptionalFactor,le_div_iff₀ (localMinorRatio_pos _ _ hne),one_mul]
  exact minor_le_marked_nonarch _ ha _ hx

end SelmerRank
