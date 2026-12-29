import SelmerRank.HigherFieldEtale
import SelmerRank.HigherCartierFlat
import SelmerRank.HigherAtlasBoundary

/-! The excess factor in the marked divisor has support inside the
reduced boundary. The second exceptional divisor adds a new factor. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
open Scheme.IdealSheafData
variable {n : ℕ} [NeZero n] {K : Type} [Field K] [NumberField K]

omit [NeZero n] in
theorem graph_marker_dvd (i : SchemeChartIndex n) :
    algebraMap _ (ChartRing i) (chartFrame i).linesPivot ∣
      algebraMap _ (ChartRing i) (chartRows i).equation := by
  rcases i with p | (p | ⟨k,hk⟩)
  · apply map_dvd
    change p.finiteFrame.linesPivot ∣ p.chartBoundary.equation
    rw [Pivot.finite_lines,Pivot.chartBoundary_equation,Pivot.boundaryEquation]
    exact dvd_mul_right _ _
  · apply map_dvd
    change p.finiteFrame.flip.linesPivot ∣ p.chartBoundary.equation
    rw [BaseFrame.flip_lines,neg_dvd,Pivot.finite_lines,Pivot.chartBoundary_equation,
      Pivot.boundaryEquation]
    exact dvd_mul_right _ _
  · have hu : IsUnit (algebraMap _ (ChartRing (.inr (.inr ⟨k,hk⟩)))
        ((mixedFrame k).linesPivot * (mixedFrame k).minorPivot)) := by
      rw [mixedFrame_pivot]
      exact IsLocalization.Away.algebraMap_isUnit (mixedPivotPolynomial k)
    rw [map_mul,IsUnit.mul_iff] at hu
    exact hu.1.dvd


theorem graph_chart_ideal_ext (I J : (scheme n).IdealSheafData)
    (h : ∀ i : SchemeChartIndex n, specIdeal (I.comap (chartMap i)) =
      specIdeal (J.comap (chartMap i))) : I = J := by
  apply stalk_ideal_ext
  intro t
  obtain ⟨i,y,hy⟩ := (atlas n).cover t
  subst t
  change (principalPatch (chartDenominator i)) at y
  let : IsOpenImmersion (chartMap i) := chartMap_open i
  let : IsIso ((chartMap i).stalkMap y) := inferInstance
  have e := congrArg (fun L => stalkIdeal L y) (spec_ideal_injective (h i))
  rw [stalk_ideal_pullback _ (chartMap i) y,stalk_ideal_pullback _ (chartMap i) y] at e
  have hf := congrArg (Ideal.map (inv ((chartMap i).stalkMap y)).hom) e
  rw [Ideal.map_map,Ideal.map_map,←CommRingCat.hom_comp,IsIso.hom_inv_id] at hf
  exact (Ideal.map_id _).symm.trans (hf.trans (Ideal.map_id _))

theorem graph_marker_le (n : ℕ) [NeZero n] :
    boundaryIdeal n ≤ (firstCenters n).comap (graphTuple n).left := by
  let M : (scheme n).IdealSheafData := (firstCenters n).comap (graphTuple n).left
  change boundaryIdeal n ≤ M
  rw [←sup_eq_right]
  apply graph_chart_ideal_ext
  intro i
  rw [comap_sup,spec_ideal_sup,graph_boundary_chart]
  change Ideal.span _ ⊔ specIdeal (((firstCenters n).comap (graphTuple n).left).comap (chartMap i)) = _
  rw [graph_markers_chart,sup_eq_right,Ideal.span_le,Set.singleton_subset_iff]
  exact Ideal.mem_span_singleton.mpr (graph_marker_dvd i)


theorem graph_marks_support (n : ℕ) [NeZero n] :
    ((tupleMarks n).comap (graphTuple n).left).support = (boundaryIdeal n).support := by
  rw [graph_marks_factor, support_mul]
  apply sup_eq_right.mpr
  by_cases hn : n - 1 = 0
  · rw [hn,pow_zero,one_eq_top,show (⊤ : (scheme n).IdealSheafData).support = ⊥ from
      (support_eq_bot_iff _).mpr rfl]
    exact bot_le
  rw [support_pow _ _ hn]
  exact support_antitone (graph_marker_le n)

theorem field_boundary_reduced (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n] :
    IsReduced ((boundaryIdeal n).comap (pullback.fst (toSpec n) (fieldProjection K))).subscheme := by
  let : IsReduced (boundaryIdeal n).subscheme := boundary_reduced n
  exact field_ideal_reduced K n _

theorem field_marks_radical (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n] :
    let p := pullback.fst (toSpec n) (fieldProjection K)
    ((tupleMarks n).comap (p ≫ (graphTuple n).left)).radical = (boundaryIdeal n).comap p := by
  intro p
  let : IsReduced ((boundaryIdeal n).comap p).subscheme := field_boundary_reduced K n
  rw [comap_comp,←vanishingIdeal_support,support_comap,graph_marks_support,←support_comap]
  exact reduced_boundary _


theorem field_boundary_exact (K : Type) [Field K] [NumberField K] (hn : 2 ≤ n)
    {B W : Scheme.{0}} {π : B ⟶ (tupleSpace n).left}
    (δ : lineSpace.left ⟶ B) (h : (tupleCenter n .diagonal).comap π = (firstCenters n).comap π * δ.ker)
    (q : W ⟶ B) (e : scheme n ≅ W) (he : e.hom ≫ q ≫ π = (graphTuple n).left) :
    let ρ := q ≫ π
    let r := pullback.fst (ρ ≫ (tupleSpace n).hom) (fieldProjection K)
    let D := (fullIdeal n).comap (r ≫ e.inv)
    D = ((tupleMarks n).comap (r ≫ ρ)).radical * δ.ker.comap (r ≫ q) := by
  intro ρ r D
  let : AlgebraicGeometry.IsIntegral (scheme n) := integral hn
  let p := pullback.fst (toSpec n) (fieldProjection K)
  let : IsReduced ((boundaryIdeal n).comap p).subscheme := field_boundary_reduced K n
  have hL : ((tupleMarks n).comap (r ≫ ρ)).radical = (boundaryIdeal n).comap (r ≫ e.inv) := by
    have hf : r ≫ e.inv ≫ (graphTuple n).left = r ≫ ρ := by rw [←he,Iso.inv_hom_id_assoc]
    rw [←hf,←Category.assoc r e.inv,comap_comp,←vanishingIdeal_support,support_comap,
      graph_marks_support,←support_comap]
    let : IsReduced ((boundaryIdeal n).comap (r ≫ e.inv)).subscheme := by
      obtain ⟨u,hu,_⟩ := field_model_iso K ρ e he
      have hh : u.inv ≫ p = r ≫ e.inv := by
        change u.inv ≫ pullback.fst (toSpec n) (fieldProjection K) = _
        rw [←Category.comp_id (pullback.fst (toSpec n) (fieldProjection K)),←e.hom_inv_id,
          ←Category.assoc (pullback.fst _ _) e.hom,←hu,Category.assoc u.hom,←Category.assoc u.inv u.hom,
          Iso.inv_hom_id,Category.id_comp]
      rw [←hh,comap_comp]
      let : IsIso u.inv := u.isIso_inv
      let : IsReduced (pullback u.inv ((boundaryIdeal n).comap p).subschemeι) :=
        isReduced_of_isOpenImmersion (pullback.snd _ _)
      exact isReduced_of_isOpenImmersion (((boundaryIdeal n).comap p).comapIso u.inv).hom
    exact reduced_boundary _
  have hG := graph_diagonal_pullback δ h (e.hom ≫ q) (by rw [Category.assoc,he])
  rw [hL]
  change (fullIdeal n).comap (r ≫ e.inv) = _
  rw [full_ideal_product,ideal_comap_mul,←hG,←comap_comp,
    Category.assoc r e.inv (e.hom ≫ q),Iso.inv_hom_id_assoc]

end SelmerRank.HigherRecord
