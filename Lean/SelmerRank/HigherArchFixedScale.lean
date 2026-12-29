import SelmerRank.HigherArchSectionRegion

/-! The scale is fixed for the whole shell before the pair is chosen. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField NumberField.InfinitePlace Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
open HigherWeilNormalized WeilPairAction QuarticPoint
variable {E : Type} [NormedField E] [CharZero E]

theorem fixed_norm_four (s : E) (hs : s ≠ 0) :
    ∃ g : QuadricWeilGroup.GroupFour E, ∀ A B C, ‖A‖ ≤ C*‖s‖^8 → ‖B‖ ≤ C*‖s‖^12 →
      ∀ i,
      ‖(four E).act g (SectionKernel.quadricSection A B) i‖ ≤ 2*(1+C)*‖s‖ := by
  obtain ⟨y,hy,hz⟩ := (four E).lift (diagonal (fourSpan s)) (diagonal (fourGram s))
    (by rw [pow_one]; exact det_four s hs)
  refine ⟨((four E).project y)⁻¹,fun A B C hA hB i => ?_⟩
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

theorem fixed_norm_five (s : E) (hs : s ≠ 0) :
    ∃ g : PfaffianWeilGroup.GroupFive E, ∀ A B C, ‖A‖ ≤ C*‖s‖^20 → ‖B‖ ≤ C*‖s‖^30 →
      ∀ i,
      ‖(five E).act g (SectionKernel.pfaffianSection A B) i‖ ≤ 2*(1+C)*‖s‖ := by
  obtain ⟨y,hy,hz⟩ := (five E).lift (diagonal (fiveSpan s)) (diagonal (fiveGram s)) (det_five s hs)
  refine ⟨((five E).project y)⁻¹,fun A B C hA hB i => ?_⟩
  rw [(five E).act_project,hy,hz,show (five E).transform = pfaffianVectorTransform from rfl,
    scale_five s hs,Pi.smul_apply,smul_eq_mul,norm_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h₁ : ‖A/s^20‖ ≤ C := by rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr hs) _)]; exact hA
  have h₂ : ‖B/s^30‖ ≤ C := by rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr hs) _)]; exact hB
  have hc := (norm_nonneg _).trans h₁
  simp only [norm_div,norm_pow] at h₁ h₂
  fin_cases i <;> simp [SectionKernel.pfaffianSection] <;> linarith

theorem fixed_norm_root (s : ℝ) (hs : s ≠ 0) :
    ∃ g : QuadricWeilGroup.GroupFour ℝ, ∀ A B u C, |A| ≤ C*|s|^8 → |B| ≤ C*|s|^12 → u^3+A*u+B=0 →
      ∀ i,
      ‖(four ℝ).act g (rootSection A u) i‖ ≤ (6+14*C)*|s| := by
  obtain ⟨y,hy,hz⟩ := (four ℝ).lift (diagonal (rootSpan s)) (diagonal (rootGram s))
    (by rw [pow_one]; exact det_root s hs)
  refine ⟨((four ℝ).project y)⁻¹,fun A B u C hA hB hu i => ?_⟩
  rw [(four ℝ).act_project,hy,hz,show (four ℝ).transform = quadricVectorTransform from rfl,
    scale_root s hs,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h₁ : |A/s^8| ≤ C := by rw [abs_div,abs_pow,div_le_iff₀ (pow_pos (abs_pos.mpr hs) _)]; exact hA
  have h₂ : |B/s^12| ≤ C := by rw [abs_div,abs_pow,div_le_iff₀ (pow_pos (abs_pos.mpr hs) _)]; exact hB
  have hc := (abs_nonneg _).trans h₁
  obtain ⟨hx,hxx⟩ := realRoot_bound _ _ (u/s^4) C h₁ h₂ (by field_simp; linear_combination hu)
  have hb : |3*(u/s^4)^2+A/s^8| ≤ 3*(1+2*C)+C := by
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ 3*(u/s^4)^2)]
    exact add_le_add (mul_le_mul_of_nonneg_left hxx (by norm_num)) h₁
  fin_cases i <;> simp [rootSection,abs_mul] <;> linarith



variable {K : Type} [Field K] [NumberField K]
attribute [local instance] QuarticPGLChart.completionNormed QuadricAdelicAction.action
local instance fixedChar (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K _).injective
attribute [local instance 2000] archActionFour archActionFive
open QuarticArchChart HigherWeilLattice

theorem fixed_place_four (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z)
    (C : ℝ) (hC : 0 < C) (h : ∀ p, quarticShellSlice a Z p → ∀ v,
      ‖(archPairCurve p v).a₄‖ ≤ C*(archQuarticScale K Z)^2 ∧
      ‖(archPairCurve p v).a₆‖ ≤ C*(archQuarticScale K Z)^3)
    (s : BranchFour K) (v : InfinitePlace K) :
    ∃ g : QuadricWeilGroup.GroupFour v.Completion,
      ∀ p, quarticShellSlice a Z p → mixedPair p ∈ tupleBase s.1 → ∀ i,
        ‖(four v.Completion).act g (sectionAt (sectionsFour s.1 s.2) p v) i‖ ≤
          (6+14*C) * height K (Real.log Z/24) := by
  let u := height K (Real.log Z/24)
  have hu : 0 < u := Real.exp_pos _
  have ht : u^4 = archQuarticScale K Z := by
    simpa only [show (6:ℝ)*((4:ℕ):ℝ) = 24 by norm_num] using height_scale (K:=K) 4 (by decide) Z hZ
  by_cases hv : v.IsReal ∧ s.1 v = true
  · let w : RealPlaces K := ⟨v,hv.1⟩
    let e := (Completion.ringEquivRealOfIsReal hv.1).symm
    have he : Isometry e := by
      intro a b
      have hm := Completion.isometry_extensionEmbeddingOfIsReal hv.1 (e a) (e b)
      change edist (e.symm (e a)) (e.symm (e b)) = _ at hm
      rw [e.symm_apply_apply,e.symm_apply_apply] at hm
      exact hm.symm
    obtain ⟨g,hg⟩ := fixed_norm_root u hu.ne'
    refine ⟨QuadricWeilGroup.liftGroup e.toRingHom g,fun p hp hσ i => ?_⟩
    have htr := section_sign s.1 p hσ w hv.2
    let z : Fin 2 → ℝ := ![p.1.1 w,p.2.1 w]
    have hr := (rootParam_inverse (s.2 v).val z htr).1
    have h0 : rootParam (s.2 v).val z 0 = z 0 := by cases h : (s.2 v).val <;> rfl
    have h1 := congrFun hr 1
    change -(rootParam (s.2 v).val z 1)^3 - rootParam (s.2 v).val z 0 * rootParam (s.2 v).val z 1 = z 1 at h1
    rw [h0] at h1
    obtain ⟨ha,hb⟩ := h p hp v
    change ‖archCompletionOfMixed v p.1‖ ≤ _ at ha
    change ‖archCompletionOfMixed v p.2‖ ≤ _ at hb
    simp only [archCompletionOfMixed,dite_eq_left hv.1,← ht,←pow_mul] at ha hb
    rw [he.norm_map_of_map_zero (map_zero _),Real.norm_eq_abs] at ha hb
    have hnorm := hg (z 0) (z 1) (rootParam (s.2 v).val z 1) C
      (by rw [abs_of_pos hu]; exact ha) (by rw [abs_of_pos hu]; exact hb) (by linarith) i
    rw [abs_of_pos hu] at hnorm
    have hsec : sectionAt (sectionsFour s.1 s.2) p v =
        e ∘ rootSection (z 0) (rootParam (s.2 v).val z 1) := by
      simp only [sectionAt,dite_eq_left hv.1,sectionsFour,hv.2,ite_true,rootBranch]
      exact congrArg (fun f => e ∘ f) (congrArg₂ rootSection h0 rfl)
    rw [hsec]
    have eq := congrFun (QuadricAdelicAction.smul_map e.toRingHom g
      (rootSection (z 0) (rootParam (s.2 v).val z 1))) i
    change ‖((QuadricWeilGroup.liftGroup e.toRingHom g) •
      (e.toRingHom ∘ rootSection (z 0) (rootParam (s.2 v).val z 1))) i‖ ≤ _
    rw [←eq,Function.comp_apply]
    change ‖e ((g • rootSection (z 0) (rootParam (s.2 v).val z 1)) i)‖ ≤ _
    rw [he.norm_map_of_map_zero (map_zero _)]
    exact hnorm
  · obtain ⟨x,hx,hn⟩ := place_scale (K:=K) v u hu
    obtain ⟨g,hg⟩ := fixed_norm_four x hx
    refine ⟨g,fun p hp _ i => ?_⟩
    obtain ⟨ha,hb⟩ := h p hp v
    rw [←ht,←hn,←pow_mul] at ha hb
    have hsec : sectionAt (sectionsFour s.1 s.2) p v =
        SectionKernel.quadricSection (archPairCurve p v).a₄ (archPairCurve p v).a₆ := by
      rw [sectionAt]
      by_cases hreal : v.IsReal
      · have hs : s.1 v ≠ true := fun hs => hv ⟨hreal,hs⟩
        simp only [dite_eq_left hreal,sectionsFour,ite_eq_right hs,sectionFour,archPairCurve,archCompletionOfMixed]
        exact quadricSection_map (Completion.ringEquivRealOfIsReal hreal).symm.toRingHom
          (p.1.1 ⟨v,hreal⟩) (p.2.1 ⟨v,hreal⟩)
      · simp only [dite_eq_right hreal,sectionsFour,sectionFour,archPairCurve,archCompletionOfMixed]
        let w : ComplexPlaces K := ⟨v,not_isReal_iff_isComplex.mp hreal⟩
        exact quadricSection_map (Completion.ringEquivComplexOfIsComplex w.property).symm.toRingHom
          (p.1.2 w) (p.2.2 w)
    rw [hsec]
    refine (hg _ _ C ha hb i).trans ?_
    rw [hn]
    exact mul_le_mul_of_nonneg_right (by linarith) hu.le


theorem fixed_shell_five (a : IntegralContent K) :
    ∃ H : ℝ, 0 < H ∧ ∀ Z : ℝ, 0 < Z →
      ∃ g : PfaffianWeilBeta.Arch K, ∀ p, quarticShellSlice a Z p →
        ∀ v i, ‖(g • sectionAt (sectionsFive K) p) v i‖ ≤ H * height K (Real.log Z/60) := by
  obtain ⟨C,hC,h⟩ := quarticShellSlice_scale a
  refine ⟨2*(1+C),by positivity,fun Z hZ => ?_⟩
  have f (v : InfinitePlace K) : ∃ g : PfaffianWeilGroup.GroupFive v.Completion,
      ∀ p, quarticShellSlice a Z p → ∀ i, ‖(five v.Completion).act g
        (sectionAt (sectionsFive K) p v) i‖ ≤ 2*(1+C)*height K (Real.log Z/60) := by
    obtain ⟨x,hx,hn⟩ := place_scale (K:=K) v (height K (Real.log Z/60)) (Real.exp_pos _)
    obtain ⟨g,hg⟩ := fixed_norm_five x hx
    refine ⟨g,fun p hp i => ?_⟩
    have ht : ‖x‖^10 = archQuarticScale K Z := by
      rw [hn]
      simpa only [show (6:ℝ)*((10:ℕ):ℝ) = 60 by norm_num] using height_scale (K:=K) 10 (by decide) Z hZ
    obtain ⟨ha,hb⟩ := h Z hZ p hp v
    rw [←ht,←pow_mul] at ha hb
    have hsec : sectionAt (sectionsFive K) p v =
        SectionKernel.pfaffianSection (archPairCurve p v).a₄ (archPairCurve p v).a₆ := by
      rw [sectionAt]
      by_cases hreal : v.IsReal
      · simp only [dite_eq_left hreal,sectionsFive,sectionFive,archPairCurve,archCompletionOfMixed]
        exact pfaffianSection_map (Completion.ringEquivRealOfIsReal hreal).symm.toRingHom
          (p.1.1 ⟨v,hreal⟩) (p.2.1 ⟨v,hreal⟩)
      · simp only [dite_eq_right hreal,sectionsFive,sectionFive,archPairCurve,archCompletionOfMixed]
        let w : ComplexPlaces K := ⟨v,not_isReal_iff_isComplex.mp hreal⟩
        exact pfaffianSection_map (Completion.ringEquivComplexOfIsComplex w.property).symm.toRingHom
          (p.1.2 w) (p.2.2 w)
    rw [hsec,← hn]
    exact hg _ _ C ha hb i
  choose g hg using f
  exact ⟨g,fun p hp v => hg v p hp⟩


theorem fixed_shell_four (a : IntegralContent K) :
    ∃ H : ℝ, 0 < H ∧ ∀ Z : ℝ, 0 < Z →
      ∃ g : BranchFour K → QuadricWeilBeta.Arch K, ∀ s p, quarticShellSlice a Z p →
        mixedPair p ∈ tupleBase s.1 → ∀ v i,
          ‖(g s • sectionAt (sectionsFour s.1 s.2) p) v i‖ ≤ H * height K (Real.log Z/24) := by
  obtain ⟨C,hC,h⟩ := quarticShellSlice_scale a
  refine ⟨6+14*C,by positivity,fun Z hZ => ?_⟩
  choose g hg using fixed_place_four a Z hZ C hC (h Z hZ)
  exact ⟨g,fun s p hp hs v => hg s v p hp hs⟩

end SelmerRank.HigherSiegel
