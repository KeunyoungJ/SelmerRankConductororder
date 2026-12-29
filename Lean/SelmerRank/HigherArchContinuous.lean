import SelmerRank.HigherArchActualArea

/-! Continuity of the inverse-orbit maps on each archimedean branch,
using the exterior real roots on the three-root locus. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open TopologicalSpace MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal MatrixGroups
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilDerivative HigherWeilLattice HigherWeilFiberVolume
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
attribute [local instance 2000] archActionFour archActionFive
variable {K : Type} [Field K] [NumberField K] {d m : ℕ}


open HigherWeilNormalized

theorem vector_coords_continuous : Continuous (vectorCoords (K:=K) (d:=d)) := by
  apply (coords d K).continuous.comp
  apply continuous_pi
  intro i
  simp only [tupleEquiv,Equiv.coe_fn_symm_mk,InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
  apply Continuous.prodMk
  · exact continuous_pi fun v => (Completion.isometryEquivRealOfIsReal v.property).isometry_toFun.continuous.comp
      ((continuous_apply i).comp (continuous_apply v.val))
  · exact continuous_pi fun v => (Completion.isometryEquivComplexOfIsComplex v.property).isometry_toFun.continuous.comp
      ((continuous_apply i).comp (continuous_apply v.val))

theorem section_continuous (S : OrbitSections K d) (p : ArchPair K)
    (hr : ∀ v, ContinuousAt (S.real v) ![p.1.1 v,p.2.1 v])
    (hc : ∀ v, ContinuousAt (S.complex v) ![p.1.2 v,p.2.2 v]) :
    ContinuousAt (sectionAt S) p := by
  apply continuousAt_pi.mpr
  intro v
  by_cases hv : v.IsReal
  · simp only [sectionAt, dite_eq_left hv]
    let w : RealPlaces K := ⟨v,hv⟩
    have h : Continuous (fun z : ArchPair K => ![z.1.1 w,z.2.1 w]) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    apply continuousAt_pi.mpr
    intro i
    have ht : ContinuousAt (S.real w ∘ fun z : ArchPair K => ![z.1.1 w,z.2.1 w]) p :=
      (hr w).comp (f:=fun z : ArchPair K => ![z.1.1 w,z.2.1 w]) (x:=p) h.continuousAt
    exact (Completion.isometryEquivRealOfIsReal hv).symm.isometry_toFun.continuous.continuousAt.comp
      ((continuous_apply i).continuousAt.comp ht)
  · simp only [sectionAt, dite_eq_right hv]
    let w : ComplexPlaces K := ⟨v,not_isReal_iff_isComplex.mp hv⟩
    have h : Continuous (fun z : ArchPair K => ![z.1.2 w,z.2.2 w]) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    apply continuousAt_pi.mpr
    intro i
    have ht : ContinuousAt (S.complex w ∘ fun z : ArchPair K => ![z.1.2 w,z.2.2 w]) p :=
      (hc w).comp (f:=fun z : ArchPair K => ![z.1.2 w,z.2.2 w]) (x:=p) h.continuousAt
    exact (Completion.isometryEquivComplexOfIsComplex w.property).symm.isometry_toFun.continuous.continuousAt.comp
      ((continuous_apply i).continuousAt.comp ht)

theorem section_four_continuous (σ : ArchSectionLabels K) (b : ArchSectionIndex σ)
    (p : ArchPair K) (hp : mixedPair p ∈ tupleBase σ) : ContinuousAt (sectionAt (sectionsFour σ b)) p := by
  have h₀ {F : Type} [NontriviallyNormedField F] : Continuous (sectionFour (F:=F)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [sectionFour,SectionKernel.quadricSection] <;> fun_prop
  refine section_continuous _ p ?_ (fun _ => h₀.continuousAt)
  intro v
  have h := hp v.val (mem_univ _)
  change mixedPair p v.val ∈ placeBase v.val (σ v.val) at h
  rw [base_real _ v.property] at h
  have h' : (![p.1.1 v,p.2.1 v] : Fin 2 → ℝ) ∈ realBase (σ v.val) := by
    change QuarticArchChart.coords (Completion.ringEquivRealOfIsReal v.property) 2 (mixedPair p v.val) ∈ realBase (σ v.val) at h
    convert h using 1
    funext i
    fin_cases i <;> simp [QuarticArchChart.coords,mixedPair,archCompletionOfMixed,v.property]
  by_cases hs : σ v.val = true
  · have ht : threeReal (p.1.1 v) (p.2.1 v) := of_decide_eq_true (h'.2.trans hs)
    simp only [sectionsFour,hs,ite_true]
    obtain ⟨L,hL⟩ := rootParam_derivative (b v.val).val ![p.1.1 v,p.2.1 v] ht
    have hf : Continuous (fun t : Fin 2 → ℝ => rootSection (t 0) (t 1)) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [rootSection] <;> fun_prop
    exact hf.continuousAt.comp hL.continuousAt
  · simp only [sectionsFour,ite_eq_right hs]
    exact h₀.continuousAt

theorem section_five_continuous (p : ArchPair K) : ContinuousAt (sectionAt (sectionsFive K)) p := by
  have h₀ {F : Type} [NontriviallyNormedField F] : Continuous (sectionFive (F:=F)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [sectionFive,SectionKernel.pfaffianSection] <;> fun_prop
  exact section_continuous _ p (fun _ => h₀.continuousAt) (fun _ => h₀.continuousAt)

theorem inverse_four_continuous (σ : ArchSectionLabels K) (b : ArchSectionIndex σ)
    (T : Set (QuadricWeilBeta.Arch K × ArchPair K))
    (hs : ∀ x ∈ T, mixedPair x.2 ∈ tupleBase σ) :
    ContinuousOn (inverseOrbit (sectionsFour σ b)) T := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  let A := QuadricWeilBeta.Arch K
  let V := Vectors K 20
  let f := fun z : A × ArchPair K => (z.1⁻¹,sectionAt (sectionsFour σ b) z.2)
  let L := fun a : A × V => action actFour a.1 a.2
  have h : Continuous L := action_joint actFour (fun _ => four_matrix) _ _ continuous_fst continuous_snd
  have h₁ : ContinuousAt (fun z : A × ArchPair K => z.1⁻¹) x := continuous_fst.inv.continuousAt
  have h₂ : ContinuousAt (fun z : A × ArchPair K => sectionAt (sectionsFour σ b) z.2) x :=
    (section_four_continuous σ b _ (hs x hx)).comp (f:=Prod.snd) (x:=x) continuous_snd.continuousAt
  have hf : ContinuousAt f x := h₁.prodMk h₂
  have he : inverseOrbit (sectionsFour σ b) = (vectorCoords ∘ L) ∘ f := by
    funext z
    exact congrArg vectorCoords (archActionFour_smul _ _)
  rw [he]
  exact (vector_coords_continuous.comp h).continuousAt.comp hf

theorem inverse_five_continuous :
    Continuous (inverseOrbit (G:=PfaffianWeilBeta.Arch K) (sectionsFive K)) := by
  apply vector_coords_continuous.comp
  simp_rw [archActionFive_smul]
  exact action_joint actFive (fun _ => five_matrix) _ _ continuous_fst.inv
    ((continuous_iff_continuousAt.mpr section_five_continuous).comp continuous_snd)


end SelmerRank.HigherSiegel

