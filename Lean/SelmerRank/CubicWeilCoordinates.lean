import SelmerRank.CubicWeilDomains

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilFinite SelmerRank.CubicWeilArch SelmerRank.QuarticArchChart
open SelmerRank.QuarticPoint SelmerRank.CubicPoint
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.CubicWeilUnfold

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

section Local
variable {E : Type} [NontriviallyNormedField E]

theorem remove_join (x : Vec 3 E) (hx : x 0 ≠ 0) (p : FreeRows E) :
    remove (CubicWeilArch.join (x,p)) = CubicWeilArch.block p := by
  have he : (fun i => CubicWeilArch.join (x,p) i 0) = x := rfl
  rw [remove,he,join_eq x hx,← Matrix.mul_assoc,Matrix.adjugate_mul,section_det x hx,
    one_smul,Matrix.one_mul]

private theorem remove_col (G : Rows 3 E) (hx : G 0 0 ≠ 0) (i : Fin 3) :
    remove G i 0 = (1 : Matrix (Fin 3) (Fin 3) E) i 0 := by
  let x := fun j => G j 0
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) E => M i 0)
    (Matrix.adjugate_mul (sectionMat x))
  rw [section_det x hx,one_smul] at h
  change ((sectionMat x).adjugate * Matrix.of G) i 0 = _
  refine Eq.trans ?_ h
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  fin_cases j <;> rfl

theorem join_remove (G : Rows 3 E) (hx : G 0 0 ≠ 0) :
    CubicWeilArch.join ((fun i => G i 0),(fun i => remove G 0 i.succ),
      (fun i j => remove G i.succ j.succ)) = G := by
  let p : FreeRows E := ((fun i => remove G 0 i.succ),fun i j => remove G i.succ j.succ)
  have he : CubicWeilArch.block p = remove G := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> first
      | rfl | exact (remove_col G hx 0).symm | exact (remove_col G hx 1).symm
      | exact (remove_col G hx 2).symm
  have hh := join_eq (fun i => G i 0) hx p
  rw [he,remove,← Matrix.mul_assoc,Matrix.mul_adjugate,section_det (fun i => G i 0) hx,one_smul,Matrix.one_mul] at hh
  exact congrArg (fun M : Matrix (Fin 3) (Fin 3) E => fun i j => M i j) hh

end Local

def PivotOK (G : Arch 3 K) := ∀ v, G v 0 0 ≠ 0

omit [NumberField K] in
theorem decompose_assemble {w : Fibre K} (hw : ∀ v, (w v).1 0 ≠ 0) :
    decompose (assemble w) = w := by
  funext v
  have he : remove (CubicWeilArch.join (w v)) = CubicWeilArch.block (w v).2 :=
    remove_join (w v).1 (hw v) (w v).2
  apply Prod.ext
  · rfl
  apply Prod.ext
  · funext i
    change remove (CubicWeilArch.join (w v)) 0 i.succ = _
    rw [he]
    fin_cases i <;> rfl
  · funext i j
    change remove (CubicWeilArch.join (w v)) i.succ j.succ = _
    rw [he]
    fin_cases i <;> fin_cases j <;> rfl

omit [NumberField K] in
theorem assemble_decompose {G : Arch 3 K} (hG : PivotOK G) :
    assemble (decompose G) = G := funext fun v => join_remove (G v) (hG v)

theorem first_ae : ∀ᵐ w ∂archSourceMeasure K, ∀ v, (w v).1 0 ≠ 0 := by
  filter_upwards [arch_join.quasiMeasurePreserving.ae (arch_regular 3 0)] with w hw
  exact fun v => (hw v).2

theorem dst_join (H : Family₂ K) (b : Dst K) :
    ∀ᵐ w ∂archSourceMeasure K, assemble w ∈ dst H b ↔
      mixedRow w ∈ rowDomain (first b.1) (tuple₂ b.2.1 b.2.2) ∧ lower w ∈ D₂ H b.2.1 := by
  filter_upwards [first_ae] with w hw
  rw [dst,mem_ofPred_eq,decompose_assemble hw,and_iff_right (show ∀ v, assemble w v 0 0 ≠ 0 from hw)]

def combineAt (r : Fin 2 → K) (h : GL (Fin 2) K) (w : Fibre K) : Fibre K := fun v =>
  ((w v).1,combine (w v).2 ((fun i => algebraMap K v.Completion (r i)),
    fun i j => (GeneralLinearGroup.map (algebraMap K v.Completion) h).val i j))

omit [NumberField K] in
theorem right_block {w : Fibre K} (hw : ∀ v, (w v).1 0 ≠ 0)
    (r : Fin 2 → K) (h : GL (Fin 2) K) :
    right (CubicWeilFinite.block r h) (assemble w) = assemble (combineAt r h w) := by
  funext v i j
  rw [right,block_map,block_arch]
  exact congrArg (fun M : Matrix (Fin 3) (Fin 3) v.Completion => M i j)
    (join_block (w v).1 (hw v) (w v).2
      ((fun i => algebraMap K v.Completion (r i)),
        fun i j => (GeneralLinearGroup.map (algebraMap K v.Completion) h).val i j)).symm

omit [NumberField K] in
theorem pivot_right_block {G : Arch 3 K} (hG : PivotOK G) (r : Fin 2 → K) (h : GL (Fin 2) K) :
    PivotOK (right (CubicWeilFinite.block r h) G) := by
  have hh : ∀ v, (decompose G v).1 0 ≠ 0 := hG
  rw [← assemble_decompose hG,right_block hh]
  exact hh

omit [NumberField K] in
theorem decompose_block {G : Arch 3 K} (hG : PivotOK G) (r : Fin 2 → K) (h : GL (Fin 2) K) :
    decompose (right (CubicWeilFinite.block r h) G) = combineAt r h (decompose G) := by
  have hh : ∀ v, (decompose G v).1 0 ≠ 0 := hG
  conv_lhs => rw [← assemble_decompose hG,right_block hh]
  exact decompose_assemble (w:=combineAt r h (decompose G)) hh

omit [NumberField K] in
theorem lower_right_block {G : Arch 3 K} (hG : PivotOK G) (r : Fin 2 → K) (h : GL (Fin 2) K) :
    lower (decompose (right (CubicWeilFinite.block r h) G)) =
      right h (lower (decompose G)) := by
  rw [decompose_block hG]
  rfl

omit [NumberField K] in
theorem row_right_shear {G : Arch 3 K} (hG : PivotOK G) (r : Fin 2 → K) :
    mixedRow (decompose (right (CubicWeilFinite.block r 1) G)) =
      fun i => mixedEmbedding K (r i) + mixedRow (decompose G) i := by
  rw [decompose_block hG]
  funext i
  rw [mixedRow,mixedRow,InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp,← map_add]
  apply congrArg
  funext v
  change (algebraMap K v.Completion (r i)) +
      ((decompose G v).2.1 ᵥ* (GeneralLinearGroup.map (algebraMap K v.Completion)
        (1 : GL (Fin 2) K)).val) i = algebraMap K v.Completion (r i) + (decompose G v).2.1 i
  rw [map_one,Units.val_one,Matrix.vecMul_one]


section Measurable
variable {E : Type} [NontriviallyNormedField E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

private theorem remove_measurable (i j : Fin 3) :
    Measurable (fun G : Rows 3 E => remove G i j) := by
  let : MeasurableSpace (Matrix (Fin 3) (Fin 3) E) := inferInstanceAs (MeasurableSpace (Rows 3 E))
  let : BorelSpace (Matrix (Fin 3) (Fin 3) E) := inferInstanceAs (BorelSpace (Rows 3 E))
  have hm : Measurable (fun G : Rows 3 E => sectionMat (fun k => G k 0)) := by
    change Measurable (fun G : Rows 3 E => fun a b => sectionMat (fun k => G k 0) a b)
    apply Measurable.of_eval
    intro a
    apply Measurable.of_eval
    intro b
    fin_cases a <;> fin_cases b <;> simp [sectionMat] <;> fun_prop
  have ha : Measurable (fun G : Rows 3 E => (sectionMat (fun k => G k 0)).adjugate) :=
    continuous_id.matrix_adjugate.measurable.comp hm
  simp only [remove,Matrix.mul_apply,Matrix.of_apply]
  exact Finset.measurable_sum _ fun k _ =>
    (((measurable_pi_apply k).comp (measurable_pi_apply i)).comp ha).mul
      ((measurable_pi_apply j).comp (measurable_pi_apply k))
private theorem split_measurable :
    Measurable (fun G : Rows 3 E =>
      ((fun i => G i 0),(fun i => remove G 0 i.succ),
        (fun i j => remove G i.succ j.succ)) : Rows 3 E → Vec 3 E × FreeRows E) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i => (measurable_pi_apply 0).comp (measurable_pi_apply i)
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i => remove_measurable 0 i.succ
  exact Measurable.of_eval fun i => Measurable.of_eval fun j => remove_measurable i.succ j.succ
end Measurable

omit [NumberField K] in
set_option maxHeartbeats 250000 in
theorem decompose_measurable : Measurable (decompose (K:=K)) := by
  apply Measurable.of_eval
  intro v
  exact (split_measurable (E:=v.Completion)).comp (measurable_pi_apply v)

omit [NumberField K] in
theorem lower_measurable : Measurable (lower (K:=K)) :=
  Measurable.of_eval fun v => (measurable_pi_apply v).snd.snd

omit [NumberField K] in
theorem mixedRow_measurable : Measurable (mixedRow (K:=K)) := by
  apply Measurable.of_eval
  intro i
  simp only [mixedRow,InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
  apply Measurable.prodMk
  · exact Measurable.of_eval fun v =>
      (Completion.isometryEquivRealOfIsReal v.property).isometry_toFun.continuous.measurable.comp
        ((measurable_pi_apply i).comp (measurable_pi_apply v.val).snd.fst)
  · exact Measurable.of_eval fun v =>
      (Completion.isometryEquivComplexOfIsComplex v.property).isometry_toFun.continuous.measurable.comp
        ((measurable_pi_apply i).comp (measurable_pi_apply v.val).snd.fst)

theorem pivotOK_measurable : MeasurableSet {G : Arch 3 K | PivotOK G} := by
  simp only [PivotOK,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro v
  exact (isOpen_ne_fun (f:=fun G : Arch 3 K => G v 0 0)
    (by fun_prop) continuous_const).measurableSet

theorem dst_measurable (H : Family₂ K) (hH : ∀ i, MeasurableSet (H i)) (b : Dst K) :
    MeasurableSet (dst H b) :=
  pivotOK_measurable.inter
    (((rowDomain_measurable _ _).preimage (mixedRow_measurable.comp decompose_measurable)).inter
      ((D₂_measurable H hH _).preimage (lower_measurable.comp decompose_measurable)))

end SelmerRank.CubicWeilUnfold
