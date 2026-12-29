import SelmerRank.HigherArchBorelRows
import SelmerRank.HigherPivotCompact

/-! The quotient coordinate map on the archimedean chart, extended by
the identity outside its regular domain. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal MatrixGroups
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilDerivative HigherWeilLattice
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K] {F : Type} [NontriviallyNormedField F] {d m n : ℕ}

theorem clear_continuous {X : Type} [TopologicalSpace X] [NeZero m]
    (A : X → Matrix (Fin m) (Fin m) F) (h : Continuous A) :
    Continuous (fun x => 1 + QuadricIntegralChart.clear (A x)) := by
  apply continuous_matrix
  intro i j
  simp only [QuadricIntegralChart.clear,Matrix.add_apply,Matrix.sub_apply,Matrix.single_apply]
  have ha (r s : Fin m) : Continuous (fun x => A x r s) :=
    (continuous_apply s).comp ((continuous_apply r).comp h)
  by_cases h : 0 = i ∧ 0 = j
  · simp only [ite_eq_left h]
    exact continuous_const.add ((ha i j).sub (ha 0 0))
  · simp only [ite_eq_right h]
    exact continuous_const.add ((ha i j).sub continuous_const)

theorem continuous_pair_four : Continuous (QuadricIntegralChart.A (R:=F)) ∧
    Continuous (QuadricIntegralChart.B (R:=F)) := by
  constructor <;> apply clear_continuous <;> apply continuous_matrix <;> intro i j
  · simp only [QuadricIntegralChart.tangent,Prod.fst_sum,Prod.smul_fst,Matrix.sum_apply,Matrix.smul_apply]
    fun_prop
  · simp only [QuadricIntegralChart.tangent,Prod.snd_sum,Prod.smul_snd,Matrix.sum_apply,Matrix.smul_apply]
    fun_prop

theorem continuous_pair_five : Continuous (PfaffianIntegralChart.A (R:=F)) ∧
    Continuous (PfaffianIntegralChart.B (R:=F)) := by
  constructor <;> apply clear_continuous <;> apply continuous_matrix <;> intro i j
  · simp only [PfaffianIntegralChart.tangent,Prod.fst_sum,Prod.smul_fst,Matrix.sum_apply,Matrix.smul_apply]
    fun_prop
  · simp only [PfaffianIntegralChart.tangent,Prod.snd_sum,Prod.smul_snd,Matrix.sum_apply,Matrix.smul_apply]
    fun_prop


theorem local_cont_four :
    Continuous (fun t : {t : Fin 18 → F // QuadricIntegralChart.Valid t} =>
      QuadricIntegralChart.point t.val t.property) := by
  let f := fun t : {t : Fin 18 → F // QuadricIntegralChart.Valid t} =>
    QuadricIntegralChart.pair t.val t.property
  have h : Continuous f :=
    (pivot_gl _ ((continuous_pair_four.1).comp continuous_subtype_val)).prodMk
      (pivot_gl _ ((continuous_pair_four.2).comp continuous_subtype_val))
  have hc : Continuous (fun t => QuadricIntegralGroup.correct (f t)) := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    have hd : Continuous (fun t => QuadricIntegralGroup.character (f t)) :=
      ((GeneralLinearGroup.continuous_det.comp h.fst).pow 1).mul (GeneralLinearGroup.continuous_det.comp h.snd)
    exact (QuadricWeilCoords.continuous_split.comp hd.inv).mul h
  exact QuotientGroup.continuous_mk.comp hc

theorem local_cont_five :
    Continuous (fun t : {t : Fin 48 → F // PfaffianIntegralChart.Valid t} =>
      PfaffianIntegralChart.point t.val t.property) := by
  let f := fun t : {t : Fin 48 → F // PfaffianIntegralChart.Valid t} =>
    PfaffianIntegralChart.pair t.val t.property
  have h : Continuous f :=
    (pivot_gl _ ((continuous_pair_five.2).comp continuous_subtype_val)).prodMk
      (pivot_gl _ ((continuous_pair_five.1).comp continuous_subtype_val))
  have hc : Continuous (fun t => PfaffianIntegralGroup.correct (f t)) := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    have hd : Continuous (fun t => PfaffianIntegralGroup.character (f t)) :=
      ((GeneralLinearGroup.continuous_det.comp h.fst).pow 2).mul (GeneralLinearGroup.continuous_det.comp h.snd)
    exact (PfaffianWeilCoords.continuous_split.comp hd.inv).mul h
  exact QuotientGroup.continuous_mk.comp hc



def pointDomain (P : TorusFormula d m n) (K : Type) [Field K] [NumberField K] :
    Set (Space d K) :=
  {t | ∀ v, IsUnit (P.A (archEval v ∘ t)).det ∧ IsUnit (P.B (archEval v ∘ t)).det}

theorem point_domain (P : TorusFormula d m n)
    (hA : ∀ v : InfinitePlace K, Continuous (P.A (R:=v.Completion)))
    (hB : ∀ v : InfinitePlace K, Continuous (P.B (R:=v.Completion)))
    (ha : ∀ v : InfinitePlace K, P.A (0 : Fin d → v.Completion) = 1)
    (hb : ∀ v : InfinitePlace K, P.B (0 : Fin d → v.Completion) = 1) :
    IsOpen (pointDomain P K) ∧ (0 : Space d K) ∈ pointDomain P K := by
  have h (v : InfinitePlace K) : Continuous (fun t : Space d K => archEval v ∘ t) :=
    continuous_pi fun i => ((continuous_apply v).comp mixedTuple_continuous).comp (continuous_apply i)
  constructor
  · rw [pointDomain,Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun v => ?_
    simp only [isUnit_iff_ne_zero]
    exact (isOpen_ne_fun ((hA v).comp (h v)).matrix_det continuous_const).inter
      (isOpen_ne_fun ((hB v).comp (h v)).matrix_det continuous_const)
  · intro v
    rw [show archEval v ∘ (0 : Space d K) = 0 by funext i; exact map_zero _,
      ha,hb]
    simp


def pointMap {G : InfinitePlace K → Type} [∀ v, One (G v)]
    (P : TorusFormula d m n)
    (s : ∀ v, ∀ t : Fin d → v.Completion, IsUnit (P.A t).det → IsUnit (P.B t).det → G v)
    (t : Space d K) : ∀ v, G v :=
  if h : t ∈ pointDomain P K then fun v => s v (archEval v ∘ t) (h v).1 (h v).2 else 1

theorem point_map {G : InfinitePlace K → Type} [∀ v, One (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, SecondCountableTopology (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    (P : TorusFormula d m n)
    (s : ∀ v, ∀ t : Fin d → v.Completion, IsUnit (P.A t).det → IsUnit (P.B t).det → G v)
    (ho : IsOpen (pointDomain P K))
    (hc : ∀ v, Continuous (fun t : {t : Fin d → v.Completion //
      IsUnit (P.A t).det ∧ IsUnit (P.B t).det} => s v t.val t.property.1 t.property.2))
    (hi : ∀ v t u ha hb hc hd, s v t ha hb = s v u hc hd → t = u) :
    Measurable (pointMap P s) ∧ InjOn (pointMap P s) (pointDomain P K) := by
  constructor
  · have h : ContinuousOn (pointMap P s) (pointDomain P K) := by
      rw [continuousOn_iff_continuous_domRestrict]
      apply continuous_pi
      intro v
      let f := fun t : pointDomain P K => (⟨archEval v ∘ t.val, t.property v⟩ :
        {t : Fin d → v.Completion // IsUnit (P.A t).det ∧ IsUnit (P.B t).det})
      have h : Continuous f := by
        apply Continuous.subtype_mk
        exact continuous_pi fun i => ((continuous_apply v).comp mixedTuple_continuous).comp
          ((continuous_apply i).comp continuous_subtype_val)
      exact ((hc v).comp h).congr fun t => by simp [pointMap,t.property,f]
    have hn := h.measurable_piecewise (continuousOn_const (c:=1)) ho.measurableSet
    convert hn using 1
    funext t
    by_cases ht : t ∈ pointDomain P K <;> simp [ht,pointMap]
  · intro t ht u hu he
    rw [pointMap,dite_eq_left ht,pointMap,dite_eq_left hu] at he
    funext i
    apply mixedTuple_injective
    funext v
    exact congrFun (hi v _ _ _ _ _ _ (congrFun he v)) i

def pointFour (t : Space 18 K) : QuadricWeilBeta.Arch K :=
  pointMap torusFour (fun _ t ha hb => QuadricIntegralChart.point t ⟨ha,hb⟩) t

theorem point_four : pointDomain torusFour K ∈ 𝓝 (0 : Space 18 K) ∧
    IsOpen (pointDomain torusFour K) ∧ Measurable (pointFour (K:=K)) ∧
    InjOn pointFour (pointDomain torusFour K) := by
  obtain ⟨ho,hz⟩ := point_domain (K:=K) torusFour (fun _ => continuous_pair_four.1)
    (fun _ => continuous_pair_four.2) (fun _ => QuadricIntegralChart.A_zero)
    (fun _ => QuadricIntegralChart.B_zero)
  exact ⟨ho.mem_nhds hz,ho,point_map torusFour _ ho (fun _ => local_cont_four)
    (fun _ t u a b c d => QuadricIntegralChart.point_injective t u ⟨a,b⟩ ⟨c,d⟩)⟩
def pointFive (t : Space 48 K) : PfaffianWeilBeta.Arch K :=
  pointMap torusFive (fun _ t ha hb => PfaffianIntegralChart.point t ⟨ha,hb⟩) t

theorem point_five : pointDomain torusFive K ∈ 𝓝 (0 : Space 48 K) ∧
    IsOpen (pointDomain torusFive K) ∧ Measurable (pointFive (K:=K)) ∧
    InjOn pointFive (pointDomain torusFive K) := by
  obtain ⟨ho,hz⟩ := point_domain (K:=K) torusFive (fun _ => continuous_pair_five.1)
    (fun _ => continuous_pair_five.2) (fun _ => PfaffianIntegralChart.A_zero)
    (fun _ => PfaffianIntegralChart.B_zero)
  exact ⟨ho.mem_nhds hz,ho,point_map torusFive _ ho (fun _ => local_cont_five)
    (fun _ t u a b c d => PfaffianIntegralChart.point_injective t u ⟨a,b⟩ ⟨c,d⟩)⟩

end SelmerRank.HigherSiegel
