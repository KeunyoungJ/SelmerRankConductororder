import SelmerRank.HigherWeilArch
import SelmerRank.HigherWeilMarked
import SelmerRank.HigherWeilFinite
import SelmerRank.CubicWeilRight

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilUnfold (Arch right Regular modulus)
open SelmerRank.CubicWeilArch (Rows Vec)
open SelmerRank.QuarticArchChart
open SelmerRank.QuarticPoint SelmerRank.CubicPoint
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.HigherWeilUnfold
open HigherWeilArch

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

abbrev Fibre (n : ℕ) (K : Type) [Field K] :=
  ∀ v : InfinitePlace K, Vec (n+1) v.Completion × Free n v.Completion

def assemble (w : Fibre n K) : Arch (n+1) K := fun v => HigherWeilArch.join (w v)

def mixedRow (w : Fibre n K) : Fin n → mixedSpace K :=
  fun i => InfiniteAdeleRing.ringEquiv_mixedSpace K (fun v => (w v).2.1 i)

def lower (w : Fibre n K) : Arch n K := fun v => (w v).2.2

/-- At a nonzero first pivot this is multiplication by the inverse of a
determinant-one section. The adjugate extends it measurably to every matrix. -/
def remove {E : Type} [NontriviallyNormedField E] (G : Rows (n+1) E) : Matrix (Fin (n+1)) (Fin (n+1)) E :=
  (sectionMat (fun i => G i 0)).adjugate * Matrix.of G

def decompose (G : Arch (n+1) K) : Fibre n K := fun v =>
  (fun i => G v i 0,fun i => remove (G v) 0 i.succ,
    fun i j => remove (G v) i.succ j.succ)

section Local
variable {E : Type} [NontriviallyNormedField E]

theorem section_det (x : Vec (n+1) E) (_hx : x 0 ≠ 0) : (sectionMat x).det = 1 := by
  rw [sectionMat,det_mul,det_mul,down_det,down_det,up_det,one_mul,one_mul]

theorem section_first (x : Vec (n+1) E) (hx : x 0 ≠ 0) (i : Fin (n+1)) :
    sectionMat x i 0 = x i := by
  have he := join_eq x hx (0 : Free n E)
  have h := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) E => M i 0) he
  simpa [join_first,Matrix.mul_apply,HigherWeilArch.block,HigherWeilArch.insert,Fin.sum_univ_succ] using h.symm

theorem remove_join (x : Vec (n+1) E) (hx : x 0 ≠ 0) (p : Free n E) :
    remove (HigherWeilArch.join (x,p)) = HigherWeilArch.block p := by
  have he : (fun i => HigherWeilArch.join (x,p) i 0) = x := funext (join_first _)
  rw [remove,he,join_eq x hx,← Matrix.mul_assoc,Matrix.adjugate_mul,section_det x hx,
    one_smul,Matrix.one_mul]

private theorem remove_col (G : Rows (n+1) E) (hx : G 0 0 ≠ 0) (i : Fin (n+1)) :
    remove G i 0 = (1 : Matrix (Fin (n+1)) (Fin (n+1)) E) i 0 := by
  let x := fun j => G j 0
  have h := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) E => M i 0)
    (Matrix.adjugate_mul (sectionMat x))
  rw [section_det x hx,one_smul] at h
  change ((sectionMat x).adjugate * Matrix.of G) i 0 = _
  refine Eq.trans ?_ h
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [section_first x hx j]
  rfl

theorem join_remove (G : Rows (n+1) E) (hx : G 0 0 ≠ 0) :
    HigherWeilArch.join ((fun i => G i 0),(fun i => remove G 0 i.succ),
      (fun i j => remove G i.succ j.succ)) = G := by
  let p : Free n E := ((fun i => remove G 0 i.succ),fun i j => remove G i.succ j.succ)
  have he : HigherWeilArch.block p = remove G := by
    apply Matrix.ext
    intro i j
    cases j using Fin.cases with
    | zero => simp [HigherWeilArch.block,HigherWeilArch.insert,Matrix.one_apply,remove_col G hx,Pi.single_apply]
    | succ j => cases i using Fin.cases <;> simp [HigherWeilArch.block,HigherWeilArch.insert,p]
  have hh := join_eq (fun i => G i 0) hx p
  rw [he,remove,← Matrix.mul_assoc,Matrix.mul_adjugate,section_det (fun i => G i 0) hx,one_smul,Matrix.one_mul] at hh
  exact congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) E => fun i j => M i j) hh

end Local

def PivotOK (G : Arch (n+1) K) := ∀ v, G v 0 0 ≠ 0

omit [NumberField K] in
theorem decompose_assemble {w : Fibre n K} (hw : ∀ v, (w v).1 0 ≠ 0) :
    decompose (assemble w) = w := by
  funext v
  have he : remove (HigherWeilArch.join (w v)) = HigherWeilArch.block (w v).2 :=
    remove_join (w v).1 (hw v) (w v).2
  apply Prod.ext
  · exact funext (join_first _)
  apply Prod.ext
  · funext i
    change remove (HigherWeilArch.join (w v)) 0 i.succ = _
    rw [he]
    simp [HigherWeilArch.block,HigherWeilArch.insert]
  · funext i j
    change remove (HigherWeilArch.join (w v)) i.succ j.succ = _
    rw [he]
    simp [HigherWeilArch.block,HigherWeilArch.insert]

omit [NumberField K] in
theorem assemble_decompose {G : Arch (n+1) K} (hG : PivotOK G) :
    assemble (decompose G) = G := funext fun v => join_remove (G v) (hG v)

theorem first_ae : ∀ᵐ w ∂archSourceMeasure n K, ∀ v, (w v).1 0 ≠ 0 := by
  filter_upwards [(arch_join (n:=n)).quasiMeasurePreserving.ae (CubicWeilArch.arch_regular (n+1) 0)] with w hw
  intro v
  exact (join_first (w v) 0).symm ▸ (hw v).2

def combineAt (r : Fin n → K) (h : GL (Fin n) K) (w : Fibre n K) : Fibre n K := fun v =>
  ((w v).1,combine (w v).2 ((fun i => algebraMap K v.Completion (r i)),
    fun i j => (GeneralLinearGroup.map (algebraMap K v.Completion) h).val i j))

omit [NumberField K] in
theorem right_block {w : Fibre n K} (hw : ∀ v, (w v).1 0 ≠ 0)
    (r : Fin n → K) (h : GL (Fin n) K) :
    right (HigherWeilMarked.block r h) (assemble w) = assemble (combineAt r h w) := by
  funext v i j
  rw [right,HigherWeilMarked.block_map]
  exact congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) v.Completion => M i j)
    (join_block (w v).1 (hw v) (w v).2
      ((fun i => algebraMap K v.Completion (r i)),
        fun i j => (GeneralLinearGroup.map (algebraMap K v.Completion) h).val i j)).symm

omit [NumberField K] in
theorem pivot_right_block {G : Arch (n+1) K} (hG : PivotOK G) (r : Fin n → K) (h : GL (Fin n) K) :
    PivotOK (right (HigherWeilMarked.block r h) G) := by
  have hh : ∀ v, (decompose G v).1 0 ≠ 0 := hG
  rw [← assemble_decompose hG,right_block hh]
  intro v
  rw [assemble,join_first]
  exact hh v

omit [NumberField K] in
theorem decompose_block {G : Arch (n+1) K} (hG : PivotOK G) (r : Fin n → K) (h : GL (Fin n) K) :
    decompose (right (HigherWeilMarked.block r h) G) = combineAt r h (decompose G) := by
  have hh : ∀ v, (decompose G v).1 0 ≠ 0 := hG
  conv_lhs => rw [← assemble_decompose hG,right_block hh]
  exact decompose_assemble (w:=combineAt r h (decompose G)) hh

omit [NumberField K] in
theorem lower_right_block {G : Arch (n+1) K} (hG : PivotOK G) (r : Fin n → K) (h : GL (Fin n) K) :
    lower (decompose (right (HigherWeilMarked.block r h) G)) =
      right h (lower (decompose G)) := by
  rw [decompose_block hG]
  rfl

omit [NumberField K] in
theorem row_right_shear {G : Arch (n+1) K} (hG : PivotOK G) (r : Fin n → K) :
    mixedRow (decompose (right (HigherWeilMarked.block r 1) G)) =
      fun i => mixedEmbedding K (r i) + mixedRow (decompose G) i := by
  rw [decompose_block hG]
  funext i
  rw [mixedRow,mixedRow,InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp,← map_add]
  apply congrArg
  funext v
  change (algebraMap K v.Completion (r i)) +
      ((decompose G v).2.1 ᵥ* (GeneralLinearGroup.map (algebraMap K v.Completion)
        (1 : GL (Fin n) K)).val) i = algebraMap K v.Completion (r i) + (decompose G v).2.1 i
  rw [map_one,Units.val_one,Matrix.vecMul_one]


section Measurable
variable {E : Type} [NontriviallyNormedField E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

private theorem remove_measurable (i j : Fin (n+1)) :
    Measurable (fun G : Rows (n+1) E => remove G i j) := by
  let : MeasurableSpace (Matrix (Fin (n+1)) (Fin (n+1)) E) := inferInstanceAs (MeasurableSpace (Rows (n+1) E))
  let : BorelSpace (Matrix (Fin (n+1)) (Fin (n+1)) E) := inferInstanceAs (BorelSpace (Rows (n+1) E))
  have hm : Measurable (fun G : Rows (n+1) E => sectionMat (fun k => G k 0)) := by
    change Measurable (fun G : Rows (n+1) E => fun a b => sectionMat (fun k => G k 0) a b)
    apply Measurable.of_eval
    intro a
    apply Measurable.of_eval
    intro b
    simp only [sectionMat, Matrix.mul_apply]
    apply Finset.measurable_sum
    intro i _
    apply Measurable.mul
    · apply Finset.measurable_sum
      intro j _
      apply Measurable.mul
      · cases j using Fin.cases with
        | zero => cases a using Fin.cases <;> simp [down,shift]; fun_prop
        | succ j => exact measurable_const
      · cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp [HigherWeilArch.up,HigherWeilArch.block,HigherWeilArch.insert,Pi.single_apply]; fun_prop
    · exact measurable_const
  have ha : Measurable (fun G : Rows (n+1) E => (sectionMat (fun k => G k 0)).adjugate) :=
    continuous_id.matrix_adjugate.measurable.comp hm
  simp only [remove,Matrix.mul_apply,Matrix.of_apply]
  exact Finset.measurable_sum _ fun k _ =>
    (((measurable_pi_apply k).comp (measurable_pi_apply i)).comp ha).mul
      ((measurable_pi_apply j).comp (measurable_pi_apply k))
private theorem split_measurable :
    Measurable (fun G : Rows (n+1) E =>
      ((fun i => G i 0),(fun i => remove G 0 i.succ),
        (fun i j => remove G i.succ j.succ)) : Rows (n+1) E → Vec (n+1) E × Free n E) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i => (measurable_pi_apply 0).comp (measurable_pi_apply i)
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i => remove_measurable 0 i.succ
  exact Measurable.of_eval fun i => Measurable.of_eval fun j => remove_measurable i.succ j.succ
end Measurable

omit [NumberField K] in
set_option maxHeartbeats 250000 in
theorem decompose_measurable : Measurable (decompose (n:=n) (K:=K)) := by
  apply Measurable.of_eval
  intro v
  exact (split_measurable (E:=v.Completion)).comp (measurable_pi_apply v)

omit [NeZero n] [NumberField K] in
theorem lower_measurable : Measurable (lower (n:=n) (K:=K)) :=
  Measurable.of_eval fun v => (measurable_pi_apply v).snd.snd

omit [NeZero n] [NumberField K] in
theorem mixedRow_measurable : Measurable (mixedRow (n:=n) (K:=K)) := by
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

omit [NeZero n] in
theorem pivotOK_measurable : MeasurableSet {G : Arch (n+1) K | PivotOK G} := by
  simp only [PivotOK,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro v
  exact (isOpen_ne_fun (f:=fun G : Arch (n+1) K => G v 0 0)
    (by fun_prop) continuous_const).measurableSet

end SelmerRank.HigherWeilUnfold
