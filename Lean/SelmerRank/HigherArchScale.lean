import SelmerRank.HigherWeilNormalized
import SelmerRank.HigherArchWindow
import SelmerRank.QuarticShellWindowBounds
import SelmerRank.QuarticArchParabolic

/-! Scale the standard degree-four and degree-five sections by
determinant-one diagonal changes. The uniform radius is the one
used in the compact core and cusp estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
open HigherWeilNormalized WeilPairAction
variable {F : Type} [Field F] [CharZero F]

def fourSpan (s : F) : Fin 2 → F := ![s⁻¹^7,s⁻¹^11]
def fourGram (s : F) : Fin 4 → F := ![1,s^4,s^6,s^8]

def fiveSpan (s : F) : Fin 5 → F := ![s^6,s^16,s^21,s^26,s^31]
def fiveGram (s : F) : Fin 5 → F := ![s⁻¹^20,s⁻¹^15,s⁻¹^10,s⁻¹^5,1]

omit [CharZero F] in
theorem det_four (s : F) (hs : s ≠ 0) :
    (diagonal (fourSpan s)).det * (diagonal (fourGram s)).det = 1 := by
  simp [det_diagonal,Fin.prod_univ_succ,fourSpan,fourGram]
  field_simp

omit [CharZero F] in
theorem det_five (s : F) (hs : s ≠ 0) :
    (diagonal (fiveSpan s)).det * (diagonal (fiveGram s)).det^2 = 1 := by
  simp [det_diagonal,Fin.prod_univ_succ,fiveSpan,fiveGram]
  field_simp

theorem scale_four (s : F) (hs : s ≠ 0) (A B : F) :
    quadricVectorTransform (SectionKernel.quadricSection A B)
      (diagonal (fourSpan s)) (diagonal (fourGram s)) =
        s • SectionKernel.quadricSection (A/s^8) (B/s^12) := by
  funext i
  rw [quadricVectorTransform_diagonal]
  fin_cases i <;> simp [quadricTorusIndex,quadricIndexPair,SectionKernel.quadricSection,
    fourSpan,fourGram] <;> field_simp

omit [CharZero F] in
theorem scale_five (s : F) (hs : s ≠ 0) (A B : F) :
    pfaffianVectorTransform (SectionKernel.pfaffianSection A B)
      (diagonal (fiveSpan s)) (diagonal (fiveGram s)) =
        s • SectionKernel.pfaffianSection (A/s^20) (B/s^30) := by
  funext i
  rw [pfaffianVectorTransform_diagonal]
  fin_cases i <;> simp [pfaffianTorusIndex,pfaffianIndexPair,SectionKernel.pfaffianSection,
    fiveSpan,fiveGram] <;> field_simp

section Bounds
variable {E : Type} [NormedField E] [CharZero E]

theorem section_norm_four (s : E) (hs : s ≠ 0) (A B : E) (C : ℝ)
    (hA : ‖A‖ ≤ C*‖s‖^8) (hB : ‖B‖ ≤ C*‖s‖^12) :
    ∃ g : QuadricWeilGroup.GroupFour E, ∀ i,
      ‖(four E).act g (SectionKernel.quadricSection A B) i‖ ≤ 2*(1+C)*‖s‖ := by
  obtain ⟨y,hy,hz⟩ := (four E).lift (diagonal (fourSpan s)) (diagonal (fourGram s))
    (by rw [pow_one]; exact det_four s hs)
  refine ⟨((four E).project y)⁻¹,fun i => ?_⟩
  rw [(four E).act_project,hy,hz,show (four E).transform = quadricVectorTransform from rfl,
    scale_four s hs,Pi.smul_apply,smul_eq_mul,norm_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h₁ : ‖A/s^8‖ ≤ C := by rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr hs) _)]; exact hA
  have h₂ : ‖B/s^12‖ ≤ C := by rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr hs) _)]; exact hB
  have hc := (norm_nonneg _).trans h₁
  have htwo : ‖(2:E)‖ ≤ 2 := by
    rw [show (2:E) = 1+1 by ring]
    exact (norm_add_le _ _).trans_eq (by norm_num)
  simp only [norm_div,norm_pow] at h₁ h₂
  fin_cases i <;> simp [SectionKernel.quadricSection,norm_mul] <;>
    nlinarith [mul_le_mul_of_nonneg_left h₂ (norm_nonneg (2:E))]

theorem section_norm_five (s : E) (hs : s ≠ 0) (A B : E) (C : ℝ)
    (hA : ‖A‖ ≤ C*‖s‖^20) (hB : ‖B‖ ≤ C*‖s‖^30) :
    ∃ g : PfaffianWeilGroup.GroupFive E, ∀ i,
      ‖(five E).act g (SectionKernel.pfaffianSection A B) i‖ ≤ 2*(1+C)*‖s‖ := by
  obtain ⟨y,hy,hz⟩ := (five E).lift (diagonal (fiveSpan s)) (diagonal (fiveGram s)) (det_five s hs)
  refine ⟨((five E).project y)⁻¹,fun i => ?_⟩
  rw [(five E).act_project,hy,hz,show (five E).transform = pfaffianVectorTransform from rfl,
    scale_five s hs,Pi.smul_apply,smul_eq_mul,norm_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h₁ : ‖A/s^20‖ ≤ C := by rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr hs) _)]; exact hA
  have h₂ : ‖B/s^30‖ ≤ C := by rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr hs) _)]; exact hB
  have hc := (norm_nonneg _).trans h₁
  simp only [norm_div,norm_pow] at h₁ h₂
  fin_cases i <;> simp [SectionKernel.pfaffianSection] <;> linarith

end Bounds

section Places
open QuarticPoint
variable {K : Type} [Field K] [NumberField K]

theorem height_scale (d : ℕ) (hd : 0 < d) (Z : ℝ) (hZ : 0 < Z) :
    height K (Real.log Z/(6*d))^d = archQuarticScale K Z := by
  have hn : (Module.finrank ℚ K:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
  have hd' : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [height,archQuarticScale,Real.rpow_def_of_pos hZ,←Real.exp_nat_mul]
  congr 1
  field_simp

omit [NumberField K] in
theorem place_scale (v : InfinitePlace K) (u : ℝ) (hu : 0 < u) :
    ∃ s : v.Completion, s ≠ 0 ∧ ‖s‖ = u := by
  refine ⟨quarticArchReal v u, (map_ne_zero _).mpr hu.ne',?_⟩
  rw [(quarticArchReal_isometry v).norm_map_of_map_zero (map_zero _),Real.norm_of_nonneg hu.le]

end Places

section Actual
open QuarticPoint
variable {K : Type} [Field K] [NumberField K]
attribute [local instance] QuarticPGLChart.completionNormed
local instance archChar (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem arch_four_bound (a : IntegralContent K) :
    ∃ H : ℝ, 0 < H ∧ ∀ Z : ℝ, 0 < Z → ∀ p, quarticShellSlice a Z p →
      ∀ v : InfinitePlace K, ∃ g : QuadricWeilGroup.GroupFour v.Completion, ∀ i,
        ‖(four v.Completion).act g
          (SectionKernel.quadricSection (archPairCurve p v).a₄ (archPairCurve p v).a₆) i‖ ≤
          H * height K (Real.log Z/24) := by
  obtain ⟨C,hC,h⟩ := quarticShellSlice_scale a
  refine ⟨2*(1+C),by positivity,fun Z hZ p hp v => ?_⟩
  obtain ⟨s,hs,hn⟩ := place_scale (K:=K) v (height K (Real.log Z/24)) (Real.exp_pos _)
  have ht : ‖s‖^4 = archQuarticScale K Z := by
    rw [hn]
    simpa only [show (6:ℝ)*((4:ℕ):ℝ) = 24 by norm_num] using height_scale (K:=K) 4 (by decide) Z hZ
  obtain ⟨hA,hB⟩ := h Z hZ p hp v
  rw [←ht,←pow_mul] at hA hB
  rw [←hn]
  exact section_norm_four s hs _ _ C hA hB

theorem arch_five_bound (a : IntegralContent K) :
    ∃ H : ℝ, 0 < H ∧ ∀ Z : ℝ, 0 < Z → ∀ p, quarticShellSlice a Z p →
      ∀ v : InfinitePlace K, ∃ g : PfaffianWeilGroup.GroupFive v.Completion, ∀ i,
        ‖(five v.Completion).act g
          (SectionKernel.pfaffianSection (archPairCurve p v).a₄ (archPairCurve p v).a₆) i‖ ≤
          H * height K (Real.log Z/60) := by
  obtain ⟨C,hC,h⟩ := quarticShellSlice_scale a
  refine ⟨2*(1+C),by positivity,fun Z hZ p hp v => ?_⟩
  obtain ⟨s,hs,hn⟩ := place_scale (K:=K) v (height K (Real.log Z/60)) (Real.exp_pos _)
  have ht : ‖s‖^10 = archQuarticScale K Z := by
    rw [hn]
    simpa only [show (6:ℝ)*((10:ℕ):ℝ) = 60 by norm_num] using height_scale (K:=K) 10 (by decide) Z hZ
  obtain ⟨hA,hB⟩ := h Z hZ p hp v
  rw [←ht,←pow_mul] at hA hB
  rw [←hn]
  exact section_norm_five s hs _ _ C hA hB

end Actual

end SelmerRank.HigherSiegel
