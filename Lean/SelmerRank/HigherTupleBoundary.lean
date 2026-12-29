import SelmerRank.HigherBlowupComparison

/-! Pullback of the product of the three marked sections in each coordinate.
The excess multiplicity along the first exceptional divisor after reduction is n - 1. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
open Scheme.IdealSheafData
variable {T Y : Scheme.{0}} {R : Type} [CommRing R] {n : ℕ}

def lineMarks : lineSpace.left.IdealSheafData :=
  (firstCenters 1).comap (tupleDiagonal 1).left

def tupleMarks (n : ℕ) : (tupleSpace n).left.IdealSheafData :=
  ∏ i : Fin n, lineMarks.comap (tupleCoord i).left

theorem spec_ideal_top : specIdeal (R := R) ⊤ = ⊤ := by
  simp [specIdeal,Ideal.map_top]

theorem ideal_comap_prod {ι : Type} (s : Finset ι) (I : ι → Y.IdealSheafData) (f : T ⟶ Y) :
    (∏ i ∈ s, I i).comap f = ∏ i ∈ s, (I i).comap f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.prod_insert hi,ideal_comap_mul,ih]

theorem spec_ideal_prod {ι : Type} (s : Finset ι) (I : ι → (fieldBase R).IdealSheafData) :
    specIdeal (∏ i ∈ s, I i) = ∏ i ∈ s, specIdeal (I i) := by
  induction s using Finset.induction_on with
  | empty => simp [spec_ideal_top]
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.prod_insert hi,spec_ideal_mul,ih]

theorem first_marked_spec [Algebra ℚ R] (f : fieldBase R ⟶ lineSpace.left)
    (v : Bool → R) (k : Bool) (hv : v k = 1) (hf : f = normalizedProjective v k hv) :
    specIdeal (lineMarks.comap f) = Ideal.span {v true * v false * (v true - v false)} := by
  rw [lineMarks,←comap_comp,firstCenters,ideal_comap_mul,ideal_comap_mul,spec_ideal_mul,spec_ideal_mul]
  have h (a : Fin 1) : (f ≫ (tupleDiagonal 1).left) ≫ (tupleCoord a).left =
      normalizedProjective v k hv := by rw [Category.assoc,tuple_diagonal_coord,Category.comp_id,hf]
  have he (d : DirectionFactor) :=
    tuple_center_pullback _ (fun _ => v) (fun _ => k) (fun _ => hv) h d
  have hs := tuple_entry_span (fun _ : Fin 1 => v) (fun _ => k) (fun _ => hv)
  rw [he,he,he,hs,hs,hs]
  simp [tupleEntry,Set.range_const,Ideal.span_singleton_mul_span_singleton]


theorem tuple_marks_spec [Algebra ℚ R] (f : fieldBase R ⟶ (tupleSpace n).left)
    (v : Fin n → Bool → R) (k : Fin n → Bool) (hv : ∀ i, v i (k i) = 1)
    (hf : ∀ i, f ≫ (tupleCoord i).left = normalizedProjective (v i) (k i) (hv i)) :
    specIdeal ((tupleMarks n).comap f) = Ideal.span {∏ i, v i true * v i false * (v i true - v i false)} := by
  rw [tupleMarks,ideal_comap_prod,spec_ideal_prod,←Ideal.prod_span_singleton]
  apply Finset.prod_congr rfl
  intro i _
  rw [←comap_comp]
  exact first_marked_spec _ _ _ _ (hf i)


theorem ideal_comap_pow (I : Y.IdealSheafData) (f : T ⟶ Y) (m : ℕ) :
    (I ^ m).comap f = (I.comap f) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,pow_succ,ideal_comap_mul,ih]

theorem spec_ideal_pow (I : (fieldBase R).IdealSheafData) (m : ℕ) :
    specIdeal (I ^ m) = specIdeal I ^ m := by
  induction m with
  | zero => simp [spec_ideal_top]
  | succ m ih => rw [pow_succ,pow_succ,spec_ideal_mul,ih]

variable [NeZero n]

theorem graph_marks_chart (i : SchemeChartIndex n) :
    specIdeal (((tupleMarks n).comap (graphTuple n).left).comap (chartMap i)) =
      Ideal.span {algebraMap _ (ChartRing i) (chartFrame i).marks} := by
  let v := fun (a : Fin n) (c : Bool) => algebraMap _ (ChartRing i)
    (if c then (chartFrame i).a a else (chartFrame i).b a)
  rw [←comap_comp,tuple_marks_spec _ v (chartFrame i).key.1 (chart_base_choice i)
    (graph_chart_coordinates i)]
  simp [v,BaseFrame.marks,map_prod]

theorem graph_markers_chart (i : SchemeChartIndex n) :
    specIdeal (((firstCenters n).comap (graphTuple n).left).comap (chartMap i)) =
      Ideal.span {algebraMap _ (ChartRing i) (chartFrame i).linesPivot} := by
  rw [firstCenters,ideal_comap_mul,ideal_comap_mul,ideal_comap_mul,ideal_comap_mul,
    spec_ideal_mul,spec_ideal_mul,←graphCenter,←graphCenter,←graphCenter,graph_center_chart,
    graph_center_chart,graph_center_chart,direction_ideal,direction_ideal,direction_ideal,
    Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton]
  unfold directionGenerator directionEntry
  rw [←map_mul,←map_mul]
  rfl


omit [NeZero n] in
theorem graph_boundary_chart (i : SchemeChartIndex n) :
    specIdeal ((boundaryIdeal n).comap (chartMap i)) =
      Ideal.span {algebraMap _ (ChartRing i) (chartRows i).equation} := by
  rw [specIdeal,Scheme.IdealSheafData.equivOfIsAffine_apply,boundaryIdeal_chartTop,
    Ideal.map_span,Set.image_singleton,chartBoundarySection]
  congr 2
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso (CommRingCat.of (ChartRing i))).inv_hom_id) _


theorem graph_marks_factor (n : ℕ) [NeZero n] :
    (tupleMarks n).comap (graphTuple n).left =
      (show (scheme n).IdealSheafData from (firstCenters n).comap (graphTuple n).left) ^ (n - 1) * boundaryIdeal n := by
  apply stalk_ideal_ext
  intro t
  obtain ⟨i,y,hy⟩ := (atlas n).cover t
  have h : ((tupleMarks n).comap (graphTuple n).left).comap (chartMap i) =
      ((show (scheme n).IdealSheafData from (firstCenters n).comap (graphTuple n).left) ^ (n - 1) * boundaryIdeal n).comap
        (chartMap i) := by
    apply spec_ideal_injective
    rw [ideal_comap_mul,ideal_comap_pow,spec_ideal_mul,spec_ideal_pow,graph_marks_chart,
      graph_markers_chart,graph_boundary_chart,Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton]
    let : IsDomain (ChartRing i) := Function.Injective.isDomain _ (chartEmbedding_injective i)
    exact Ideal.span_singleton_eq_span_singleton.mpr (chart_divisor_equations i).1
  subst t
  change (principalPatch (chartDenominator i)) at y
  let : IsOpenImmersion (chartMap i) := chartMap_open i
  let : IsIso ((chartMap i).stalkMap y) := inferInstance
  have he := congrArg (fun I => stalkIdeal I y) h
  rw [stalk_ideal_pullback _ (chartMap i) y,stalk_ideal_pullback _ (chartMap i) y] at he
  have hf := congrArg (Ideal.map (inv ((chartMap i).stalkMap y)).hom) he
  rw [Ideal.map_map,Ideal.map_map,←CommRingCat.hom_comp,IsIso.hom_inv_id] at hf
  exact (Ideal.map_id _).symm.trans (hf.trans (Ideal.map_id _))

end SelmerRank.HigherRecord
