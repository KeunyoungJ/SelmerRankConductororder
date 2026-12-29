import SelmerRank.HigherArchSectionRegion

/-! Recover the normalized invariants of every branch before applying a
window or a linear translate. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField NumberField.InfinitePlace
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HigherWeilLattice QuarticPoint QuarticArchChart
attribute [local instance] QuarticPGLChart.completionNormed
attribute [local instance 2000] archActionFour archActionFive
variable {K : Type} [Field K] [NumberField K]
local instance windowChar (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem invariant_four_map {F E : Type} [Field F] [Field E] [CharZero F] [CharZero E]
    (φ : F →+* E) (x : Fin 20 → F) : invFour (φ ∘ x) = φ ∘ invFour x := by
  funext i
  fin_cases i
  · change quadricDeltaStarInvariantPair.evalA (φ ∘ x) / 331776 = φ (quadricDeltaStarInvariantPair.evalA x / 331776)
    rw [map_div₀,map_ofNat,quadricDeltaStarInvariantPair.evalA_map]
    rfl
  · change quadricDeltaStarInvariantPair.evalB (φ ∘ x) / 191102976 = φ (quadricDeltaStarInvariantPair.evalB x / 191102976)
    rw [map_div₀,map_ofNat,quadricDeltaStarInvariantPair.evalB_map]
    rfl

theorem root_invariant (b : Bool) (p : Fin 2 → ℝ) (hp : threeReal (p 0) (p 1)) :
    invFour (rootBranch b p) = p := by
  have h := congrFun (rootParam_inverse b p hp).1 1
  have h0 : rootParam b p 0 = p 0 := by cases b <;> rfl
  change -(rootParam b p 1)^3 - rootParam b p 0 * rootParam b p 1 = p 1 at h
  rw [h0] at h
  rw [rootBranch,h0,inv_root _ (p 1) _ (by linarith)]
  funext i
  fin_cases i <;> rfl

theorem section_invariant_four (s : BranchFour K) (p : ArchPair K)
    (hp : mixedPair p ∈ tupleBase s.1) (v : InfinitePlace K) :
    invFour (sectionAt (sectionsFour s.1 s.2) p v) = mixedPair p v := by
  rw [sectionAt]
  by_cases hv : v.IsReal
  · let w : RealPlaces K := ⟨v,hv⟩
    let φ := (Completion.ringEquivRealOfIsReal hv).symm.toRingHom
    let z : Fin 2 → ℝ := ![p.1.1 w,p.2.1 w]
    rw [dite_eq_left hv]
    change invFour (φ ∘ (sectionsFour s.1 s.2).real w z) = _
    rw [invariant_four_map]
    have h : invFour ((sectionsFour s.1 s.2).real w z) = z := by
      by_cases hs : s.1 v = true
      · simp only [sectionsFour,w,hs,ite_true]
        exact root_invariant _ _ (section_sign s.1 p hp w hs)
      · simp only [sectionsFour,w,ite_eq_right hs]
        exact invFour_section _
    rw [h]
    funext i
    fin_cases i <;> simp only [mixedPair,archCompletionOfMixed,dite_eq_left hv] <;> rfl
  · let w : ComplexPlaces K := ⟨v,not_isReal_iff_isComplex.mp hv⟩
    let φ := (Completion.ringEquivComplexOfIsComplex w.property).symm.toRingHom
    let z : Fin 2 → ℂ := ![p.1.2 w,p.2.2 w]
    rw [dite_eq_right hv]
    change invFour (φ ∘ sectionFour z) = _
    rw [invariant_four_map,invFour_section]
    funext i
    fin_cases i <;> simp only [mixedPair,archCompletionOfMixed,dite_eq_right hv] <;> rfl


theorem section_invariant_five (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (p : ArchPair K) (v : InfinitePlace K) :
    invFive hD N₀ (sectionAt (sectionsFive K) p v) = mixedPair p v := by
  rw [←invFive_section hD N₀ (mixedPair p v)]
  apply congrArg
  rw [sectionAt]
  by_cases hv : v.IsReal
  · simp only [dite_eq_left hv,sectionsFive,sectionFive,mixedPair,archCompletionOfMixed]
    exact pfaffianSection_map (Completion.ringEquivRealOfIsReal hv).symm.toRingHom
      (p.1.1 ⟨v,hv⟩) (p.2.1 ⟨v,hv⟩)
  · simp only [dite_eq_right hv,sectionsFive,sectionFive,mixedPair,archCompletionOfMixed]
    let w : ComplexPlaces K := ⟨v,not_isReal_iff_isComplex.mp hv⟩
    exact pfaffianSection_map (Completion.ringEquivComplexOfIsComplex w.property).symm.toRingHom
      (p.1.2 w) (p.2.2 w)


theorem invariant_window_four (s : BranchFour K) (p : ArchPair K)
    (hp : mixedPair p ∈ tupleBase s.1) (u : QuadricWeilBeta.Arch K)
    (y : Fin 20 → K) (hy : embedding y = vectorCoords (u • sectionAt (sectionsFour s.1 s.2) p)) :
    ∀ v : InfinitePlace K, (algebraMap K v.Completion) ∘ invFour y = mixedPair p v := by
  apply arch_invariant_four
  rw [←coords_embed] at hy
  have h := vectorCoords_injective hy
  intro v
  rw [h]
  exact (invFour_act (u v) _).trans (section_invariant_four s p hp v)

theorem invariant_window_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (p : ArchPair K) (u : PfaffianWeilBeta.Arch K)
    (y : Fin 50 → K) (hy : embedding y = vectorCoords (u • sectionAt (sectionsFive K) p)) :
    ∀ v : InfinitePlace K, (algebraMap K v.Completion) ∘ invFive hD N₀ y = mixedPair p v := by
  apply arch_invariant_five
  rw [←coords_embed] at hy
  have h := vectorCoords_injective hy
  intro v
  rw [h]
  exact (invFive_act hInv hD N₀ (u v) _).trans (section_invariant_five hD N₀ p v)


theorem window_witness {G : Type} [Group G] {d : ℕ} [MulAction G (Vectors K d)]
    (S : OrbitSections K d) (h g : G) (W : Set G) (D : Set (ArchPair K)) (j : ℕ)
    (x : Index d K → ℝ) (hx : x ∈ branchWindow S h g W D (j+1)) :
    ∃ p ∈ D, ∃ w ∈ W, x = vectorCoords (g • (w • (h • sectionAt S p))) := by
  obtain ⟨p,hp,hw⟩ := hx
  obtain ⟨f,hf,_⟩ := (Set.le_encard_iff_exists_fin_injective _ _).mp hw
  exact ⟨p,hp,f 0,(hf 0).1,(hf 0).2⟩

theorem window_mono {G : Type} [Group G] {d : ℕ} [MulAction G (Vectors K d)]
    (S : OrbitSections K d) (h g : G) (W : Set G) {D B : Set (ArchPair K)} (j : ℕ)
    (hD : D ⊆ B) : branchWindow S h g W D j ⊆ branchWindow S h g W B j :=
  fun _ ⟨p,hp,hx⟩ => ⟨p,hD hp,hx⟩

theorem window_test_four (h : BranchFour K → QuadricWeilBeta.Arch K)
    (g : QuadricWeilBeta.Arch K) (W : Set (QuadricWeilBeta.Arch K))
    (D : Set (ArchPair K)) (hr : ∀ p ∈ D, archRegular p)
    (j : LayerFour K) (y : Fin 20 → K) (hy : embedding y ∈ windowFour h g W D j)
    (c : ℕ) (f : Labels K 20 c → ArchPair K → ℝ) :
    (∃ l : Pair K, invFour y 0 = l.val.1 ∧ invFour y 1 = l.val.2) ∧
      ∀ l, cut c invFour f l y = 1 → embedding y ∈ windowFour h g W {p ∈ D | f l p = 1} j := by
  obtain ⟨p,hp,hw⟩ := hy
  obtain ⟨w,hw',_⟩ := (Set.le_encard_iff_exists_fin_injective _ _).mp hw
  have he := invariant_window_four j.1 p hp.2 (g * w 0 * h j.1) y
    (by rw [mul_smul,mul_smul]; exact (hw' 0).2)
  obtain ⟨h₁,h₂⟩ := arch_label c invFour f p (hr p hp.1) y he
  exact ⟨h₁,fun l hl => ⟨p,⟨⟨hp.1,(h₂ l).symm.trans hl⟩,hp.2⟩,hw⟩⟩

theorem window_test_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (h g : PfaffianWeilBeta.Arch K) (W : Set (PfaffianWeilBeta.Arch K))
    (D : Set (ArchPair K)) (hr : ∀ p ∈ D, archRegular p)
    (j : LayerFive K) (y : Fin 50 → K) (hy : embedding y ∈ windowFive h g W D j)
    (c : ℕ) (f : Labels K 50 c → ArchPair K → ℝ) :
    (∃ l : Pair K, invFive hD N₀ y 0 = l.val.1 ∧ invFive hD N₀ y 1 = l.val.2) ∧
      ∀ l, cut c (invFive hD N₀) f l y = 1 → embedding y ∈ windowFive h g W {p ∈ D | f l p = 1} j := by
  obtain ⟨p,hp,hw⟩ := hy
  obtain ⟨w,hw',_⟩ := (Set.le_encard_iff_exists_fin_injective _ _).mp hw
  have he := invariant_window_five hInv hD N₀ p (g * w 0 * h) y
    (by rw [mul_smul,mul_smul]; exact (hw' 0).2)
  obtain ⟨h₁,h₂⟩ := arch_label c (invFive hD N₀) f p (hr p hp) y he
  exact ⟨h₁,fun l hl => ⟨p,⟨hp,(h₂ l).symm.trans hl⟩,hw⟩⟩

end SelmerRank.HigherRecord
