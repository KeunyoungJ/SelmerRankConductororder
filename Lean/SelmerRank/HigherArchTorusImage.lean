import SelmerRank.HigherArchPointMap
import SelmerRank.HigherArchTorusPush

/-! Compare a rectangle in additive torus coordinates with the Borel
matrix chart without choosing a measurable scalar correction. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal MatrixGroups
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilDerivative HigherWeilLattice
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K] {d m n : ℕ}

def torusValue (a : TorusArch K) : mixedSpace K :=
  InfiniteAdeleRing.ringEquiv_mixedSpace K (PfaffianWeilTorus.val a)

theorem torus_value_eval (a : TorusArch K) (v : InfinitePlace K) :
    archEval v (torusValue a) = (a v).val := by
  change mixedTuple (torusValue a) v = _
  rw [torusValue,←CubicWeilLattice.tupleEquiv_mul]
  exact congrFun ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm_apply_apply _) v

theorem torus_value_image (P : Set (mixedSpace K))
    (hP : ∀ a ∈ P, CubicWeilUnit.Regular (mixedTuple a)) :
    torusValue '' (PfaffianWeilTorus.val ⁻¹' (mixedTuple '' P)) = P := by
  ext x
  constructor
  · rintro ⟨a,⟨y,hy,h⟩,rfl⟩
    have he : torusValue a = y := by
      apply mixedTuple_injective
      funext v
      rw [mixedTuple,←archEval_apply,torus_value_eval]
      exact (congrFun h v).symm
    rw [he]
    exact hy
  · intro hx
    let a := PfaffianWeilTorus.lift (mixedTuple x)
    have h := PfaffianWeilTorus.val_lift (hP x hx)
    refine ⟨a,⟨x,hx,h.symm⟩,?_⟩
    apply mixedTuple_injective
    funext v
    rw [mixedTuple,←archEval_apply,torus_value_eval]
    exact congrFun h v

def unitRows (Q : TorusFormula d m n) (z : TorusArch K × Space d K × TorusArch K) :=
  inputRows Q (torusValue z.1) z.2.1 (torusValue z.2.2)

theorem unit_rows_image (Q : TorusFormula d m n) (P B : Set (mixedSpace K)) (U : Set (Space d K))
    (hP : ∀ a ∈ P, CubicWeilUnit.Regular (mixedTuple a))
    (hB : ∀ b ∈ B, CubicWeilUnit.Regular (mixedTuple b)) :
    unitRows Q '' ((PfaffianWeilTorus.val ⁻¹' (mixedTuple '' P)) ×ˢ
      (U ×ˢ (PfaffianWeilTorus.val ⁻¹' (mixedTuple '' B)))) =
      (fun x : mixedSpace K × Space d K × mixedSpace K => inputRows Q x.1 x.2.1 x.2.2) ''
        (P ×ˢ (U ×ˢ B)) := by
  let f := fun x : mixedSpace K × Space d K × mixedSpace K => inputRows Q x.1 x.2.1 x.2.2
  change (f ∘ Prod.map torusValue (Prod.map id torusValue)) '' _ = _
  rw [Set.image_comp,Set.prodMap_image_prod,Set.prodMap_image_prod,Set.image_id,
    torus_value_image P hP,torus_value_image B hB]


theorem borel_unit_four (a b a' b' : TorusArch K) (g : QuadricWeilBeta.Arch K)
    (t : Space 18 K) (ht : t ∈ pointDomain torusFour K)
    (he : borelRowsFour (a,g,b) = unitRows torusFour (a',t,b')) (v : InfinitePlace K) :
    let s := (QuadricWeilSection.section_all (F:=v.Completion)).choose (g v)
    let r := archEval v ∘ t
    let k : QuadricWeilGroup.Kernel v.Completion := QuadricIntegralGroup.correct (QuadricIntegralChart.pair r (ht v))
    QuadricWeilGroup.split (a v) * (s * QuadricWeilGroup.central (b v)).val =
      QuadricWeilGroup.split (a' v) * (k * QuadricWeilGroup.central (b' v)).val := by
  have h := input_rows torusFour (torusValue a') t (torusValue b') v
  rw [torus_value_eval,torus_value_eval] at h
  have h' := lift_entries_four (a' v) (b' v) (archEval v ∘ t) (ht v)
  apply Prod.ext <;> apply Units.ext
  · exact (congrFun (congrArg Prod.fst he) v).trans (h.1.trans h'.1.symm)
  · exact (congrFun (congrArg Prod.snd he) v).trans (h.2.trans h'.2.symm)

theorem borel_unit_five (a b a' b' : TorusArch K) (g : PfaffianWeilBeta.Arch K)
    (t : Space 48 K) (ht : t ∈ pointDomain torusFive K)
    (he : borelRowsFive (a,g,b) = unitRows torusFive (a',t,b')) (v : InfinitePlace K) :
    let s := (PfaffianWeilSection.section_all (F:=v.Completion)).choose (g v)
    let r := archEval v ∘ t
    let k : PfaffianWeilGroup.Kernel v.Completion := PfaffianIntegralGroup.correct (PfaffianIntegralChart.pair r (ht v))
    PfaffianWeilGroup.split (a v) * (s * PfaffianWeilGroup.central (b v)).val =
      PfaffianWeilGroup.split (a' v) * (k * PfaffianWeilGroup.central (b' v)).val := by
  have h := input_rows torusFive (torusValue a') t (torusValue b') v
  rw [torus_value_eval,torus_value_eval] at h
  have h' := lift_entries_five (a' v) (b' v) (archEval v ∘ t) (ht v)
  apply Prod.ext <;> apply Units.ext
  · exact (congrFun (congrArg Prod.snd he) v).trans (h.2.trans h'.2.symm)
  · exact (congrFun (congrArg Prod.fst he) v).trans (h.1.trans h'.1.symm)


theorem pointMap_eq {G : InfinitePlace K → Type} [∀ v, One (G v)]
    (P : TorusFormula d m n)
    (s : ∀ v, ∀ t : Fin d → v.Completion, IsUnit (P.A t).det → IsUnit (P.B t).det → G v)
    (t : Space d K) (ht : t ∈ pointDomain P K) :
    pointMap P s t = fun v => s v (archEval v ∘ t) (ht v).1 (ht v).2 := by
  rw [pointMap,dite_eq_left ht]

theorem unit_fiber_four (a : TorusArch K) (g : QuadricWeilBeta.Arch K) (b a' : TorusArch K)
    (t : Space 18 K) (b' : TorusArch K) (ht : t ∈ pointDomain torusFour K)
    (he : borelRowsFour (a,g,b) = unitRows torusFour (a',t,b')) :
    a = a' ∧ g = pointFour t ∧ ∃ c, c*b=b' ∧
      ∀ d e, borelRowsFour (a,g,d) = unitRows torusFour (a',t,e) → c*d=e := by
  have h (v : InfinitePlace K) := fiber_four (a v) (b v) (a' v) (b' v) (g v)
    _ _ ((QuadricWeilSection.section_all (F:=v.Completion)).choose_spec.2 (g v))
    (borel_unit_four a b a' b' g t ht he v)
  refine ⟨funext (fun v => (h v).1),?_,fun v => (h v).2.2.choose,
    funext (fun v => (h v).2.2.choose_spec.1),?_⟩
  · exact (funext fun v => (h v).2.1).trans (pointMap_eq torusFour
      (fun _ u ha hb => QuadricIntegralChart.point u ⟨ha,hb⟩) t ht).symm
  · intro d e hd
    exact funext fun v => (h v).2.2.choose_spec.2 (d v) (e v) (borel_unit_four a d a' e g t ht hd v)
theorem unit_fiber_five (a : TorusArch K) (g : PfaffianWeilBeta.Arch K) (b a' : TorusArch K)
    (t : Space 48 K) (b' : TorusArch K) (ht : t ∈ pointDomain torusFive K)
    (he : borelRowsFive (a,g,b) = unitRows torusFive (a',t,b')) :
    a = a' ∧ g = pointFive t ∧ ∃ c, c*b=b' ∧
      ∀ d e, borelRowsFive (a,g,d) = unitRows torusFive (a',t,e) → c*d=e := by
  have h (v : InfinitePlace K) := fiber_five (a v) (b v) (a' v) (b' v) (g v)
    _ _ ((PfaffianWeilSection.section_all (F:=v.Completion)).choose_spec.2 (g v))
    (borel_unit_five a b a' b' g t ht he v)
  refine ⟨funext (fun v => (h v).1),?_,fun v => (h v).2.2.choose,
    funext (fun v => (h v).2.2.choose_spec.1),?_⟩
  · exact (funext fun v => (h v).2.1).trans (pointMap_eq torusFive
      (fun _ u ha hb => PfaffianIntegralChart.point u ⟨ha,hb⟩) t ht).symm
  · intro d e hd
    exact funext fun v => (h v).2.2.choose_spec.2 (d v) (e v) (borel_unit_five a d a' e g t ht hd v)


theorem torus_image_bound {G : Type} [MeasurableSpace G]
    (Q : TorusFormula d m n) (μ : Measure G) [SFinite μ]
    (Y : TorusArch K × G × TorusArch K → CubicWeilUnfold.Arch m K × CubicWeilUnfold.Arch n K)
    (hY : MeasurePreserving Y ((PfaffianWeilTorus.archMeasure K).prod
      (μ.prod (PfaffianWeilTorus.archMeasure K))) ((CubicWeilArch.archGauge K m).prod
        (CubicWeilArch.archGauge K n))) (p : Space d K → G)
    (U : Set (Space d K)) (P B : Set (mixedSpace K)) (E : Set G)
    (hP : MeasurableSet P) (hB : MeasurableSet B) (hE : MeasurableSet E)
    (hp : ∀ a ∈ P, CubicWeilUnit.Regular (mixedTuple a))
    (hb : ∀ b ∈ B, CubicWeilUnit.Regular (mixedTuple b))
    (hF : MeasurableSet ((fun x : mixedSpace K × Space d K × mixedSpace K =>
      inputRows Q x.1 x.2.1 x.2.2) '' (P ×ˢ (U ×ˢ B))))
    (hi : InjOn p U) (hu : p '' U ⊆ E)
    (h : ∀ a g b a' t b', t ∈ U → Y (a,g,b) = unitRows Q (a',t,b') →
      a = a' ∧ g = p t ∧ ∃ c : TorusArch K, c*b=b' ∧
        ∀ d e, Y (a,g,d) = unitRows Q (a',t,e) → c*d=e) :
    ((CubicWeilArch.archGauge K m).prod (CubicWeilArch.archGauge K n))
      ((fun x : mixedSpace K × Space d K × mixedSpace K =>
        inputRows Q x.1 x.2.1 x.2.2) '' (P ×ˢ (U ×ˢ B))) ≤
      CubicWeilArch.archCentral K (mixedTuple '' P) * (μ E * CubicWeilArch.archCentral K (mixedTuple '' B)) := by
  have he : MeasurableEmbedding (mixedTuple (K:=K)) :=
    mixedTuple_continuous.measurable.measurableEmbedding mixedTuple_injective
  rw [←unit_rows_image Q P B U hp hb] at hF ⊢
  rw [←torus_val_image P hP,←torus_val_image B hB]
  exact torus_image _ _ _ _ hY PfaffianWeilTorus.arch_mul_preserving _ p U _ _ E
    (PfaffianWeilTorus.val_measurable (he.measurableSet_image.mpr hP))
    (PfaffianWeilTorus.val_measurable (he.measurableSet_image.mpr hB)) hE hF hi hu h

end SelmerRank.HigherSiegel
