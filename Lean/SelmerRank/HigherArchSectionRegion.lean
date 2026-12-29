import SelmerRank.HigherArchSectionGraph
import SelmerRank.HigherArchWindowRegion

/-! Transport the section graphs from each place to the real coordinates
used for the projected lattice estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Set
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilNormalized HigherWeilLattice
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper completionCharZero
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {T : Type}

theorem sign_region (σ : ArchSectionLabels K) (D : T → Set (ArchPair K))
    (hD : UniformRegion D) (hr : ∀ t, ∀ p ∈ D t, archRegular p) :
    UniformRegion (fun t => signBase (D t) σ) := by
  have h : RealExpRegion (ArchPair K) (fun p => tupleLabel (mixedPair p) = σ) := by
    have e : (fun p => tupleLabel (mixedPair p) = σ) = fun p =>
        ∀ v, archSignLabel v (archMixedLinear v p.1) (archMixedLinear v p.2) = σ v := by
      funext p
      apply propext
      rw [funext_iff]
      refine forall_congr' fun v => ?_
      have h₁ : (QuarticArchChart.shortCurve (mixedPair p v)).a₄ = archCompletionOfMixed v p.1 := rfl
      have h₂ : (QuarticArchChart.shortCurve (mixedPair p v)).a₆ = archCompletionOfMixed v p.2 := rfl
      rw [tupleLabel,archCurveLabel,h₁,h₂,archCompletionOfMixed_apply,archCompletionOfMixed_apply]
    rw [e]
    exact RealExpRegion.all _ fun v => archSignLabel_definable v _ _ _
      (RealExpComplex.linear ((archMixedLinear v).comp (LinearMap.fst ℝ (mixedSpace K) (mixedSpace K))))
      (RealExpComplex.linear ((archMixedLinear v).comp (LinearMap.snd ℝ (mixedSpace K) (mixedSpace K))))
  convert hD.inter ((constant_region _ h).reindex (fun _ : T => ())) using 1
  funext t
  ext p
  rw [signBase,mem_inter_iff,mem_inter_iff,mem_preimage,mem_ofPred_eq]
  refine and_congr_right fun hp => ?_
  exact (tupleBase_iff σ _).trans (and_iff_right (mixedPair_regular (hr t p hp)))

theorem section_coords (S : OrbitSections K d) (p : ArchPair K) (x : Index d K → ℝ) :
    x = vectorCoords (sectionAt S p) ↔
      (∀ v : RealPlaces K, (fun i => ((coords d K).symm x i).1 v) =
        S.real v ![p.1.1 v,p.2.1 v]) ∧
      ∀ v : ComplexPlaces K, (fun i => ((coords d K).symm x i).2 v) =
        S.complex v ![p.1.2 v,p.2.2 v] := by
  rw [vectorCoords,← ContinuousLinearEquiv.symm_apply_eq,Equiv.eq_symm_apply,
    funext_iff]
  change (∀ v, mixedVector d ((coords d K).symm x) v = sectionAt S p v) ↔ _
  constructor
  · intro h
    constructor
    · intro v
      funext i
      have hv := congrFun (h v.val) i
      simp only [mixedVector,mixedTuple,sectionAt,archCompletionOfMixed,dite_eq_left v.property] at hv
      exact (Completion.ringEquivRealOfIsReal v.property).symm.injective hv
    · intro v
      funext i
      have hv := congrFun (h v.val) i
      have hn : ¬ v.val.IsReal := not_isReal_iff_isComplex.mpr v.property
      simp only [mixedVector,mixedTuple,sectionAt,archCompletionOfMixed,dite_eq_right hn] at hv
      exact (Completion.ringEquivComplexOfIsComplex v.property).symm.injective hv
  · rintro ⟨h₁,h₂⟩ v
    funext i
    by_cases hv : v.IsReal
    · simp only [mixedVector,mixedTuple,sectionAt,archCompletionOfMixed,dite_eq_left hv]
      exact congrArg _ (congrFun (h₁ ⟨v,hv⟩) i)
    · simp only [mixedVector,mixedTuple,sectionAt,archCompletionOfMixed,dite_eq_right hv]
      exact congrArg _ (congrFun (h₂ ⟨v,not_isReal_iff_isComplex.mp hv⟩) i)


abbrev SectionArgs (K : Type) [Field K] [NumberField K] (d : ℕ) :=
  (Index d K → ℝ) × ArchPair K

theorem section_region (S : OrbitSections K d) (D : T → Set (ArchPair K)) (hD : UniformRegion D)
    (R : SectionArgs K d → Prop) (hR : RealExpRegion _ R)
    (h : ∀ t, ∀ p ∈ D t, ∀ x, R (x,p) ↔ x = vectorCoords (sectionAt S p)) :
    UniformRegion (fun t => sectionImage S (D t)) := by
  have hc := ((constant_region R hR).reindex (fun _ : T => ())).cut_image hD
  convert hc using 1
  funext t
  ext x
  exact ⟨fun ⟨p,hp,he⟩ => ⟨p,hp,(h t p hp x).mpr he.symm⟩,
    fun ⟨p,hp,he⟩ => ⟨p,hp,((h t p hp x).mp he).symm⟩⟩

theorem real_section_entries (v : RealPlaces K) :
    RealExpScalar (SectionArgs K d) (fun z => z.2.1.1 v) ∧
    RealExpScalar (SectionArgs K d) (fun z => z.2.2.1 v) ∧
    ∀ i, RealExpScalar (SectionArgs K d) (fun z => ((coords d K).symm z.1 i).1 v) := by
  let x := LinearMap.fst ℝ (Index d K → ℝ) (ArchPair K)
  let p := LinearMap.snd ℝ (Index d K → ℝ) (ArchPair K)
  exact ⟨RealExpScalar.linear ((realPlaceLinear v).comp ((LinearMap.fst ℝ _ _).comp p)),
    RealExpScalar.linear ((realPlaceLinear v).comp ((LinearMap.snd ℝ _ _).comp p)),
    fun i => RealExpScalar.linear ((realPlaceLinear v).comp
      ((LinearMap.proj i).comp ((coords d K).symm.toLinearMap.comp x)))⟩

theorem complex_section_entries (v : ComplexPlaces K) :
    RealExpComplex (SectionArgs K d) (fun z => z.2.1.2 v) ∧
    RealExpComplex (SectionArgs K d) (fun z => z.2.2.2 v) ∧
    ∀ i, RealExpComplex (SectionArgs K d) (fun z => ((coords d K).symm z.1 i).2 v) := by
  let x := LinearMap.fst ℝ (Index d K → ℝ) (ArchPair K)
  let p := LinearMap.snd ℝ (Index d K → ℝ) (ArchPair K)
  exact ⟨RealExpComplex.linear ((complexPlaceLinear v).comp ((LinearMap.fst ℝ _ _).comp p)),
    RealExpComplex.linear ((complexPlaceLinear v).comp ((LinearMap.snd ℝ _ _).comp p)),
    fun i => RealExpComplex.linear ((complexPlaceLinear v).comp
      ((LinearMap.proj i).comp ((coords d K).symm.toLinearMap.comp x)))⟩

theorem section_image_five (D : T → Set (ArchPair K)) (hD : UniformRegion D) :
    UniformRegion (fun t => sectionImage (sectionsFive K) (D t)) := by
  refine section_region _ D hD (fun z =>
    (∀ v : RealPlaces K, (fun i => ((coords 50 K).symm z.1 i).1 v) =
      sectionFive ![z.2.1.1 v,z.2.2.1 v]) ∧
    ∀ v : ComplexPlaces K, (fun i => ((coords 50 K).symm z.1 i).2 v) =
      sectionFive ![z.2.1.2 v,z.2.2.2 v]) ?_ (fun _ p _ x => (section_coords (sectionsFive K) p x).symm)
  refine (RealExpRegion.all _ fun v => ?_).and (RealExpRegion.all _ fun v => ?_)
  · obtain ⟨ha,hb,hy⟩ := real_section_entries (d:=50) v
    exact section_real_five _ _ _ ha hb hy
  · obtain ⟨ha,hb,hy⟩ := complex_section_entries (d:=50) v
    exact section_complex_five _ _ _ ha hb hy


theorem section_sign (σ : ArchSectionLabels K) (p : ArchPair K) (hp : mixedPair p ∈ tupleBase σ)
    (v : RealPlaces K) (hv : σ v.val = true) : threeReal (p.1.1 v) (p.2.1 v) := by
  have h := congrFun ((tupleBase_iff σ _).mp hp).2 v.val
  change archSignLabel v.val (Completion.extensionEmbedding v.val (archCompletionOfMixed v.val p.1))
    (Completion.extensionEmbedding v.val (archCompletionOfMixed v.val p.2)) = σ v.val at h
  rw [archCompletionOfMixed_apply,archCompletionOfMixed_apply,archSignLabel,ite_eq_left v.property,hv] at h
  simp only [archMixedLinear,dite_eq_left v.property,LinearMap.comp_apply] at h
  exact of_decide_eq_true h

theorem section_image_four (s : BranchFour K) (D : T → Set (ArchPair K))
    (hD : UniformRegion D) (hr : ∀ t, ∀ p ∈ D t, archRegular p) :
    UniformRegion (fun t => sectionImage (sectionsFour s.1 s.2) (signBase (D t) s.1)) := by
  let S := sectionsFour s.1 s.2
  refine section_region S _ (sign_region s.1 D hD hr) (fun z =>
    (∀ v : RealPlaces K, (s.1 v.val = true → threeReal (z.2.1.1 v) (z.2.2.1 v)) ∧
      (fun i => ((coords 20 K).symm z.1 i).1 v) = S.real v ![z.2.1.1 v,z.2.2.1 v]) ∧
    ∀ v : ComplexPlaces K, (fun i => ((coords 20 K).symm z.1 i).2 v) =
      sectionFour ![z.2.1.2 v,z.2.2.2 v]) ?_ ?_
  · refine (RealExpRegion.all _ fun v => ?_).and (RealExpRegion.all _ fun v => ?_)
    · obtain ⟨ha,hb,hy⟩ := real_section_entries (d:=20) v
      by_cases h : s.1 v.val = true
      · simp only [S,sectionsFour,h,ite_true,true_implies]
        exact section_real_root _ _ _ _ ha hb hy
      · simp [S,sectionsFour,h]
        exact section_real_four _ _ _ ha hb hy
    · obtain ⟨ha,hb,hy⟩ := complex_section_entries (d:=20) v
      exact section_complex_four _ _ _ ha hb hy
  · intro t p hp x
    rw [section_coords]
    exact and_congr (forall_congr' fun v => and_iff_right (section_sign s.1 p hp.2 v)) Iff.rfl


theorem actual_region_four (h : T → BranchFour K → QuadricWeilBeta.Arch K)
    (g : T → QuadricWeilBeta.Arch K) (D : T → Set (ArchPair K)) (hD : UniformRegion D)
    (hr : ∀ t, ∀ p ∈ D t, archRegular p) (j : LayerFour K) :
    UniformRegion (fun t => windowFour (h t) (g t)
      (pivotWindow (fun v => WeilPairAction.four v.Completion) 0) (D t) j) :=
  window_four_region h g D (fun s => section_image_four s D hD hr) j

theorem actual_region_five (h g : T → PfaffianWeilBeta.Arch K)
    (D : T → Set (ArchPair K)) (hD : UniformRegion D) (j : LayerFive K) :
    UniformRegion (fun t => windowFive (h t) (g t)
      (pivotWindow (fun v => WeilPairAction.five v.Completion) 0) (D t) j) :=
  window_five_region h g D (section_image_five D hD) j

end SelmerRank.HigherSiegel
