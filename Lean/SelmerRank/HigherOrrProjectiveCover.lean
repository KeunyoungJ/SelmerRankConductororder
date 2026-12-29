import SelmerRank.HigherOrrProjectiveLower

/-! Projective reductions for the binary quartic and ternary cubic
actions, with the integral subgroup at every finite place. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField Matrix MulOpposite
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherRecord
open HigherSiegel CubicSiegel
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem projective_integer (γ : SpecialLinearGroup (Fin (n+1)) (𝓞 K)) (v : FinitePrime K) :
    localGL v (GeneralLinearGroup.map (algebraMap K (LocalField v))
      (dualGL (n+1) (SpecialLinearGroup.mapGL K γ))⁻¹).val :=
  (PfaffianWeilLocal.mem_ordinary v _).mp
    (arrow_standard_local _ (dual_arrow _ (orr_integral_arrow γ)).inv v)

theorem projective_integer_two (γ : SpecialLinearGroup (Fin 2) (𝓞 K)) :
    projectiveTranspose (SpecialLinearGroup.mapGL K γ) ∈ quarticAdjointIntegralGroup K := by
  change ∀ v : FinitePrime K, rationalQuarticLocalMap v (op (ProjGenLinGroup.mk
    (dualGL 2 (SpecialLinearGroup.mapGL K γ))⁻¹)) ∈ localQuarticU v
  intro v
  rw [rationalQuarticLocalMap_mk,localQuarticU_mem_mk,localProjectiveRightRel_one_iff]
  exact ⟨1,one_ne_zero,_,projective_integer γ v,by rw [one_smul]⟩

theorem projective_integer_three (γ : SpecialLinearGroup (Fin 3) (𝓞 K)) :
    projectiveTranspose (SpecialLinearGroup.mapGL K γ) ∈ cubicAdjointIntegralGroup K := by
  change ∀ v : FinitePrime K, rationalCubicLocalMap v (op (ProjGenLinGroup.mk
    (dualGL 3 (SpecialLinearGroup.mapGL K γ))⁻¹)) ∈ localCubicU v
  intro v
  rw [rationalCubicLocalMap_mk]
  exact localCubicU_mem_gl v _ (projective_integer γ v)

theorem projective_columns : QuarticArchCompactColumns (projectiveCompact K 1) := by
  intro k hk v G hG i
  obtain ⟨z,hz,hn⟩ := projective_norms v (k v) (hk v (Set.mem_univ v)) G hG
  rw [hz,←(hn i).2,Fin.sum_univ_two]

omit [NumberField K] in
theorem projective_rows : CompactRows (projectiveCompact K 2) := by
  intro k hk v G hG i
  obtain ⟨z,_,hn⟩ := projective_norms v (k v) (hk v (Set.mem_univ v)) G hG
  exact (hn i).1.trans (hn i).2.symm


theorem orr_projective_two (h : OrrSL K 1) : QuarticOrrSiegelCoverInput K := by
  obtain ⟨D,Ω,t,ht,hΩ,hw,h⟩ := projective_orr_cover h
  refine ⟨D.image projectiveTranspose,projectiveArchMap K 1 '' Ω,projectiveCompact K 1,t,
    hΩ.image projective_arch_continuous,?_,projective_compact,projective_columns,ht,?_⟩
  · rintro _ ⟨w,h₁,rfl⟩ v
    exact lower_projective_two (w v) (hw w h₁ v)
  · intro x
    obtain ⟨γ,d,hd,w,h₁,r,hr,hrat,c,hc,he⟩ := h x
    refine ⟨_,projective_integer_two γ,_,Finset.mem_image_of_mem projectiveTranspose hd,
      _,Set.mem_image_of_mem (projectiveArchMap K 1) h₁,r 1 / r 0,hrat 0,c,hc,?_⟩
    rw [he]
    exact congrArg₂ (· * ·) (funext (projective_map_rational _))
      (congrArg₂ (· * ·) (funext (projective_map_rational _))
        (congrArg (fun z => projectiveArchMap K 1 w * z * c)
          (funext fun v => split_projective_two v r hr)))

theorem orr_projective_three (h : OrrSL K 2) : CubicOrrSiegelCoverInput K := by
  obtain ⟨D,Ω,t,ht,hΩ,hw,h⟩ := projective_orr_cover h
  refine ⟨D.image projectiveTranspose,projectiveArchMap K 2 '' Ω,projectiveCompact K 2,t,
    hΩ.image projective_arch_continuous,?_,projective_compact,projective_rows,ht,?_⟩
  · rintro _ ⟨w,h₁,rfl⟩ v
    exact lower_projective_three (w v) (hw w h₁ v)
  · intro x
    obtain ⟨γ,d,hd,w,h₁,r,hr,hrat,c,hc,he⟩ := h x
    refine ⟨_,projective_integer_three γ,_,Finset.mem_image_of_mem projectiveTranspose hd,
      _,Set.mem_image_of_mem (projectiveArchMap K 2) h₁,r 1 / r 0,hrat 0,r 2 / r 1,hrat 1,c,hc,?_⟩
    rw [he]
    exact congrArg₂ (· * ·) (funext (projective_map_rational _))
      (congrArg₂ (· * ·) (funext (projective_map_rational _))
        (congrArg (fun z => projectiveArchMap K 2 w * z * c)
          (funext fun v => split_projective_three v r hr)))

end SelmerRank.HigherRecord
