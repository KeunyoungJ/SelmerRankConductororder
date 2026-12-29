import SelmerRank.HigherArchOutputLinear

/-! Assemble the orbit map and its Jacobian from the individual
real and complex charts. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal MatrixGroups
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilDerivative HigherWeilLattice HigherWeilRepresentation
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
attribute [local instance 2000] archActionFour archActionFive
variable {K : Type} [Field K] [NumberField K] {d m : ℕ}

structure OrbitSections (K : Type) [Field K] (d : ℕ) where
  real : RealPlaces K → (Fin 2 → ℝ) → Fin d → ℝ
  complex : ComplexPlaces K → (Fin 2 → ℂ) → Fin d → ℂ

def sectionAt (S : OrbitSections K d) (p : ArchPair K) : Vectors K d := fun v =>
  if hv : v.IsReal then
    (Completion.ringEquivRealOfIsReal hv).symm ∘ S.real ⟨v,hv⟩ ![p.1.1 ⟨v,hv⟩,p.2.1 ⟨v,hv⟩]
  else
    let w : ComplexPlaces K := ⟨v,not_isReal_iff_isComplex.mp hv⟩
    (Completion.ringEquivComplexOfIsComplex w.property).symm ∘ S.complex w ![p.1.2 w,p.2.2 w]

def outputChart (P : Formula m d) (S : OrbitSections K d) :
    (Axis m → mixedSpace K) → Axis m → mixedSpace K :=
  mixedMap (fun v => P.chart (S.real v)) (fun v => P.chart (S.complex v))

def outputBase (m : ℕ) (p : ArchPair K) : Axis m → mixedSpace K := Sum.elim 0 ![p.1,p.2]

theorem output_eval (P : Formula m d) (S : OrbitSections K d) (v : InfinitePlace K)
    (t : Space m K) (p : ArchPair K) :
    archEval v ∘ outputChart P S (Sum.elim t ![p.1,p.2]) =
      P.act (P.den (archEval v ∘ t))⁻¹ (archEval v ∘ t) (sectionAt S p v) ∘ P.index := by
  let x := Sum.elim t ![p.1,p.2]
  by_cases hv : v.IsReal
  · let f := (Completion.ringEquivRealOfIsReal hv).symm.toRingHom
    let u := (placeEquiv K (Axis m) x).1 ⟨v,hv⟩
    have he : archEval v ∘ t = f ∘ (u ∘ Sum.inl) := by
      funext i
      rw [Function.comp_apply,archEval_apply,archCompletionOfMixed,dite_eq_left hv]
      rfl
    rw [he,sectionAt,dite_eq_left hv,←P.den_map,←map_inv₀]
    have he' := P.act_map f (P.den (u ∘ Sum.inl))⁻¹ (u ∘ Sum.inl)
      (S.real ⟨v,hv⟩ ![p.1.1 ⟨v,hv⟩,p.2.1 ⟨v,hv⟩])
    refine Eq.trans ?_ (congrArg (fun a => a ∘ P.index) he')
    funext i
    rw [Function.comp_apply,archEval_apply,archCompletionOfMixed,dite_eq_left hv]
    have hu : u ∘ Sum.inr = ![p.1.1 ⟨v,hv⟩,p.2.1 ⟨v,hv⟩] := by
      funext j
      fin_cases j <;> rfl
    change f (P.act _ _ (S.real _ (u ∘ Sum.inr)) _) = _
    rw [hu]
    rfl
  · let h := not_isReal_iff_isComplex.mp hv
    let f := (Completion.ringEquivComplexOfIsComplex h).symm.toRingHom
    let u := (placeEquiv K (Axis m) x).2 ⟨v,h⟩
    have he : archEval v ∘ t = f ∘ (u ∘ Sum.inl) := by
      funext i
      rw [Function.comp_apply,archEval_apply,archCompletionOfMixed,dite_eq_right hv]
      rfl
    rw [he,sectionAt,dite_eq_right hv,←P.den_map,←map_inv₀]
    have he' := P.act_map f (P.den (u ∘ Sum.inl))⁻¹ (u ∘ Sum.inl)
      (S.complex ⟨v,h⟩ ![p.1.2 ⟨v,h⟩,p.2.2 ⟨v,h⟩])
    refine Eq.trans ?_ (congrArg (fun a => a ∘ P.index) he')
    funext i
    rw [Function.comp_apply,archEval_apply,archCompletionOfMixed,dite_eq_right hv]
    have hu : u ∘ Sum.inr = ![p.1.2 ⟨v,h⟩,p.2.2 ⟨v,h⟩] := by
      funext j
      fin_cases j <;> rfl
    change f (P.act _ _ (S.complex _ (u ∘ Sum.inr)) _) = _
    rw [hu]
    rfl


def chartOutput (P : Formula m d) (S : OrbitSections K d) (z : Space m K × ArchPair K) :
    Index d K → ℝ :=
  coords d K (axisTarget K P.index (outputChart P S ((axisSource K m).symm z)))

theorem chart_output (P : Formula m d) (S : OrbitSections K d)
    (t : Space m K) (p : ArchPair K) :
    chartOutput P S (t,p) = vectorCoords (fun v =>
      P.act (P.den (archEval v ∘ t))⁻¹ (archEval v ∘ t) (sectionAt S p v)) := by
  unfold chartOutput vectorCoords
  apply congrArg (coords d K)
  apply (tupleEquiv d K).injective
  rw [Equiv.apply_symm_apply]
  have ha : (axisSource K m).symm (t,p) = Sum.elim t ![p.1,p.2] := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  rw [ha]
  let x := outputChart P S (Sum.elim t ![p.1,p.2])
  funext v i
  change archEval v (axisTarget K P.index x i) = _
  obtain ⟨j,rfl⟩ := P.index.surjective i
  rw [axisTarget,MeasurableEquiv.piCongrLeft_apply_apply]
  exact congrFun (output_eval P S v t p) j

theorem output_field_four {F : Type} [Field F] [CharZero F]
    (t : Fin 18 → F) (ht : QuadricIntegralChart.Valid t) (x : Fin 20 → F) :
    QuadricWeilOperator.chartAction t x =
      (WeilPairAction.four F).act (QuadricIntegralChart.point t ht)⁻¹ x := by
  let g := QuadricIntegralGroup.correct (QuadricIntegralChart.pair t ht)
  exact ((WeilPairAction.four F).act_project g x).trans
    (QuadricWeilOperator.chartAction_eq t ht x).symm |>.symm

theorem chart_output_four (S : OrbitSections K 20) (t : Space 18 K) (p : ArchPair K)
    (ht : t ∈ pointDomain torusFour K) :
    chartOutput HigherWeilLocalCharts.four S (t,p) = vectorCoords ((pointFour t)⁻¹ • sectionAt S p) := by
  rw [chart_output]
  apply congrArg vectorCoords
  funext v
  have h : pointFour t v = QuadricIntegralChart.point (archEval v ∘ t) (ht v) :=
    congrFun (pointMap_eq torusFour (fun _ u ha hb => QuadricIntegralChart.point u ⟨ha,hb⟩) t ht) v
  change QuadricWeilOperator.chartAction (archEval v ∘ t) (sectionAt S p v) =
    (WeilPairAction.four v.Completion).act (pointFour t v)⁻¹ (sectionAt S p v)
  rw [h]
  exact output_field_four _ (ht v) _

theorem output_field_five {F : Type} [Field F] [CharZero F]
    (t : Fin 48 → F) (ht : PfaffianIntegralChart.Valid t) (x : Fin 50 → F) :
    PfaffianWeilOperator.chartAction t x =
      (WeilPairAction.five F).act (PfaffianIntegralChart.point t ht)⁻¹ x := by
  let g := PfaffianIntegralGroup.correct (PfaffianIntegralChart.pair t ht)
  exact ((WeilPairAction.five F).act_project g x).trans
    (PfaffianWeilOperator.chartAction_eq t ht x).symm |>.symm

theorem chart_output_five (S : OrbitSections K 50) (t : Space 48 K) (p : ArchPair K)
    (ht : t ∈ pointDomain torusFive K) :
    chartOutput HigherWeilLocalCharts.five S (t,p) = vectorCoords ((pointFive t)⁻¹ • sectionAt S p) := by
  rw [chart_output]
  apply congrArg vectorCoords
  funext v
  have h : pointFive t v = PfaffianIntegralChart.point (archEval v ∘ t) (ht v) :=
    congrFun (pointMap_eq torusFive (fun _ u ha hb => PfaffianIntegralChart.point u ⟨ha,hb⟩) t ht) v
  change PfaffianWeilOperator.chartAction (archEval v ∘ t) (sectionAt S p v) =
    (WeilPairAction.five v.Completion).act (pointFive t v)⁻¹ (sectionAt S p v)
  rw [h]
  exact output_field_five _ (ht v) _



theorem output_cut (P : Formula m d) (S : OrbitSections K d) (p : ArchPair K) (J : ℚ) (hJ : J ≠ 0)
    (hr : ∀ v, ∃ L : (Axis m → ℝ) →L[ℝ] (Axis m → ℝ),
      HasStrictFDerivAt (P.chart (S.real v)) L (base m ![p.1.1 v,p.2.1 v]) ∧ L.det = (J:ℝ))
    (hc : ∀ v, ∃ L : (Axis m → ℂ) →L[ℂ] (Axis m → ℂ),
      HasStrictFDerivAt (P.chart (S.complex v)) L (base m ![p.1.2 v,p.2.2 v]) ∧ L.det = (J:ℂ))
    (c : ℝ≥0) (h : ENNReal.ofReal (‖(J:ℝ)‖^Module.finrank ℚ K) < c) :
    ∃ U ∈ 𝓝 ((0 : Space m K),p), InjOn (chartOutput P S) U ∧
      ∀ T ⊆ U, volume (chartOutput P S '' T) ≤ c * volume T := by
  have h₁ (v : RealPlaces K) : (placeEquiv K (Axis m) (outputBase m p)).1 v = base m ![p.1.1 v,p.2.1 v] := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  have h₂ (v : ComplexPlaces K) : (placeEquiv K (Axis m) (outputBase m p)).2 v = base m ![p.1.2 v,p.2.2 v] := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  obtain ⟨U,ho,hu,hi,hv⟩ := mixed_cut (fun v => P.chart (S.real v)) (fun v => P.chart (S.complex v))
    (outputBase m p) J hJ (fun v => by rw [h₁]; exact hr v) (fun v => by rw [h₂]; exact hc v) c h
  let a := axisSource K m
  let b := (axisTarget K P.index).trans (coords d K).toHomeomorph.toMeasurableEquiv
  have hb : MeasurePreserving b volume volume :=
    coords_measurePreserving.comp (axisTarget_preserving K P.index)
  have ha : Continuous a.symm := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr i => fin_cases i
               · exact continuous_snd.fst
               · exact continuous_snd.snd
  have he : a.symm (0,p) = outputBase m p := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  refine ⟨a.symm ⁻¹' U,ha.continuousAt (he.symm ▸ ho.mem_nhds hu),?_⟩
  exact chart_transfer volume volume volume a b (axisSource_preserving K m) hb _ U c hi hv

end SelmerRank.HigherSiegel
