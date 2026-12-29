import SelmerRank.QuarticArchInvariantPushforward
import SelmerRank.ArchRadialMeasure
import SelmerRank.QuarticShellWindowSupport

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter MulOpposite NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.QuarticPGLChart SelmerRank.QuarticPoint
open scoped Classical ENNReal MatrixGroups Topology NumberField BigOperators

namespace SelmerRank.QuarticArchChart

attribute [local instance] completionNormed completionSecondCountable completionMeasurable completionBorel
attribute [local instance] completionProper completionCharZero
variable {K : Type} [Field K] [NumberField K]

def mixedPlaceVolume (v : InfinitePlace K) : Measure v.Completion :=
  if h : v.IsReal then volume.map (Completion.ringEquivRealOfIsReal h).symm
  else volume.map (Completion.ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp h)).symm

omit [NumberField K] in
theorem mixedPlaceVolume_haar (v : InfinitePlace K) : (mixedPlaceVolume v).IsAddHaarMeasure := by
  unfold mixedPlaceVolume
  split
  · rename_i h
    exact coords_haar _ (Completion.isometryEquivRealOfIsReal h).symm.isometry_toFun volume
  · rename_i h
    exact coords_haar _ (Completion.isometryEquivComplexOfIsComplex
      (not_isReal_iff_isComplex.mp h)).symm.isometry_toFun volume

attribute [local instance] mixedPlaceVolume_haar

def mixedTuple (x : mixedSpace K) (v : InfinitePlace K) := archCompletionOfMixed v x

omit [NumberField K] in
theorem mixedTuple_measurable : Measurable (mixedTuple (K:=K)) := by
  apply Measurable.of_eval
  intro v
  unfold mixedTuple archCompletionOfMixed
  split
  · rename_i h
    exact (Completion.isometryEquivRealOfIsReal h).symm.isometry_toFun.continuous.measurable.comp
      ((measurable_pi_apply _).comp measurable_fst)
  · rename_i h
    exact (Completion.isometryEquivComplexOfIsComplex
      (not_isReal_iff_isComplex.mp h)).symm.isometry_toFun.continuous.measurable.comp
      ((measurable_pi_apply _).comp measurable_snd)

theorem mixedTuple_volume_rect (S : ∀ v : InfinitePlace K,Set v.Completion)
    (hS : ∀ v,MeasurableSet (S v)) :
    volume (mixedTuple ⁻¹' Set.pi Set.univ S) = ∏ v,mixedPlaceVolume v (S v) := by
  let R (v : RealPlaces K) := (Completion.ringEquivRealOfIsReal v.property).symm ⁻¹' S v.val
  let C (v : ComplexPlaces K) := (Completion.ringEquivComplexOfIsComplex v.property).symm ⁻¹' S v.val
  have he : mixedTuple ⁻¹' Set.pi Set.univ S=Set.pi Set.univ R ×ˢ Set.pi Set.univ C := by
    ext x
    constructor
    · intro hx
      constructor
      · rintro ⟨v,hv⟩ _
        have h := hx v trivial
        rw [mixedTuple,archCompletionOfMixed,dite_eq_left hv] at h
        exact h
      · rintro ⟨v,hv⟩ _
        have h := hx v trivial
        rw [mixedTuple,archCompletionOfMixed,dite_eq_right (not_isReal_iff_isComplex.mpr hv)] at h
        exact h
    · intro hx v _
      unfold mixedTuple archCompletionOfMixed
      split
      · rename_i hv
        exact hx.1 ⟨v,hv⟩ trivial
      · rename_i hv
        exact hx.2 ⟨v,not_isReal_iff_isComplex.mp hv⟩ trivial
  rw [he,Measure.volume_eq_prod,Measure.prod_prod,volume_pi_pi,volume_pi_pi]
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun v : InfinitePlace K=>v.IsReal)
    (fun v=>mixedPlaceVolume v (S v))]
  congr 1
  · refine Finset.prod_congr rfl (fun v _=>?_ )
    rw [mixedPlaceVolume,dite_eq_left v.property]
    exact (Measure.map_apply
      (Completion.isometryEquivRealOfIsReal v.property).symm.isometry_toFun.continuous.measurable
      (hS _)).symm
  · let e : {v : InfinitePlace K // ¬v.IsReal} ≃ ComplexPlaces K :=
      Equiv.subtypeEquivRight (fun v=>not_isReal_iff_isComplex)
    symm
    refine Fintype.prod_equiv e _ _ (fun v=>?_ )
    rw [mixedPlaceVolume,dite_eq_right v.property]
    exact Measure.map_apply
      (Completion.isometryEquivComplexOfIsComplex
        (not_isReal_iff_isComplex.mp v.property)).symm.isometry_toFun.continuous.measurable (hS _)

def mixedVector (n : ℕ) (x : Fin n→mixedSpace K) : ArchVector K n :=
  fun v i=>mixedTuple (x i) v

omit [NumberField K] in
theorem mixedVector_measurable (n : ℕ) : Measurable (mixedVector (K:=K) n) :=
  Measurable.of_eval fun v=>Measurable.of_eval fun i=>
    (measurable_pi_apply v).comp (mixedTuple_measurable.comp (measurable_pi_apply i))

abbrev Flat (K : Type) [Field K] (n : ℕ) :=
  ∀ t : InfinitePlace K × Fin n,t.1.Completion

def flat (n : ℕ) (x : ArchVector K n) : Flat K n := fun t=>x t.1 t.2

def unflat (n : ℕ) (x : Flat K n) : ArchVector K n := fun v i=>x (v,i)

omit [NumberField K] in
theorem flat_measurable (n : ℕ) : Measurable (flat (K:=K) n) :=
  Measurable.of_eval fun t=>(measurable_pi_apply t.2).comp (measurable_pi_apply t.1)

omit [NumberField K] in
theorem unflat_measurable (n : ℕ) : Measurable (unflat (K:=K) n) :=
  Measurable.of_eval fun v=>Measurable.of_eval fun i=>measurable_pi_apply (v,i)

theorem mixedVector_map (n : ℕ) :
    Measure.map (mixedVector (K:=K) n) volume=archVectorHaar (K:=K) mixedPlaceVolume n := by
  let ν := Measure.pi (fun t : InfinitePlace K × Fin n=>mixedPlaceVolume t.1)
  have h₁ : Measure.map (flat n ∘ mixedVector n) volume=ν := by
    symm
    apply Measure.pi_eq
    intro S hS
    rw [Measure.map_apply ((flat_measurable n).comp (mixedVector_measurable n))
      (MeasurableSet.univ_pi hS)]
    have he : (flat n ∘ mixedVector n) ⁻¹' Set.pi Set.univ S =
        Set.pi Set.univ (fun i=>mixedTuple ⁻¹' Set.pi Set.univ (fun v=>S (v,i))) := by
      ext x
      exact ⟨fun h i _ v _=>h (v,i) trivial,fun h t _=>h t.2 trivial t.1 trivial⟩
    rw [he,volume_pi_pi,Fintype.prod_prod_type_right]
    exact Finset.prod_congr rfl fun i _=>mixedTuple_volume_rect _ (fun v=>hS (v,i))
  have h₂ : Measure.map (flat n) (archVectorHaar mixedPlaceVolume n)=ν := by
    symm
    apply Measure.pi_eq
    intro S hS
    rw [Measure.map_apply (flat_measurable n) (MeasurableSet.univ_pi hS)]
    have he : flat n ⁻¹' Set.pi Set.univ S =
        Set.pi Set.univ (fun v=>Set.pi Set.univ (fun i=>S (v,i))) := by
      ext x
      exact ⟨fun h v _ i _=>h (v,i) trivial,fun h t _=>h t.1 trivial t.2 trivial⟩
    rw [he,archVectorHaar,Measure.pi_pi,Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun v _=>Measure.pi_pi _ _
  rw [←Measure.map_map (flat_measurable n) (mixedVector_measurable n)] at h₁
  have h := congrArg (Measure.map (unflat n)) (h₁.trans h₂.symm)
  rwa [Measure.map_map (unflat_measurable n) (flat_measurable n),
    Measure.map_map (unflat_measurable n) (flat_measurable n),
    show unflat (K:=K) n ∘ flat n=id from rfl,Measure.map_id,Measure.map_id] at h

def mixedPair (p : ArchPair K) : ArchVector K 2 :=
  fun v=>![archCompletionOfMixed v p.1,archCompletionOfMixed v p.2]

theorem mixedPair_measurable : Measurable (mixedPair (K:=K)) := by
  apply Measurable.of_eval
  intro v
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact (measurable_pi_apply v).comp (mixedTuple_measurable.comp measurable_fst)
  · exact (measurable_pi_apply v).comp (mixedTuple_measurable.comp measurable_snd)

theorem mixedPair_embedding : MeasurableEmbedding (mixedPair (K:=K)) := by
  let : StandardBorelSpace (RealPlaces K→ℝ) := StandardBorelSpace.pi_countable
  let : StandardBorelSpace (ComplexPlaces K→ℂ) := StandardBorelSpace.pi_countable
  let : StandardBorelSpace (mixedSpace K) := StandardBorelSpace.prod
  let : StandardBorelSpace (ArchPair K) := StandardBorelSpace.prod
  apply mixedPair_measurable.measurableEmbedding
  intro p q h
  exact Prod.ext (archCompletionOfMixed_ext (fun v=>congrFun (congrFun h v) 0))
    (archCompletionOfMixed_ext (fun v=>congrFun (congrFun h v) 1))

theorem mixedPair_map :
    Measure.map (mixedPair (K:=K)) volume=archVectorHaar (K:=K) mixedPlaceVolume 2 := by
  have hh := (volume_preserving_finTwoArrow (mixedSpace K)).map_eq
  have he : mixedPair ∘ MeasurableEquiv.finTwoArrow=mixedVector (K:=K) 2 := by
    funext x v i
    fin_cases i <;> rfl
  rw [←hh,Measure.map_map mixedPair_measurable MeasurableEquiv.finTwoArrow.measurable,he,
    mixedVector_map]

theorem mixedPair_regular {p : ArchPair K} (hp : SelmerRank.archRegular p) :
    mixedPair p∈regularTuple K := by
  intro v
  have h := archPairCurve_elliptic p (fun v=>(hp v).2.2) v
  rw [WeierstrassCurve.isElliptic_iff,isUnit_iff_ne_zero,WeierstrassCurve.Δ_of_isShortNF] at h
  exact (mul_ne_zero_iff.mp h).2

end SelmerRank.QuarticArchChart
