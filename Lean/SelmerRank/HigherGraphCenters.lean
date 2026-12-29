import SelmerRank.HigherTupleLift
import SelmerRank.HigherBaseIdeals
import SelmerRank.HigherDiagonalIdeal

/-! Pullbacks of the centers along the actual tuple projection of the
graph, and their product identity on the graph. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
open Scheme.IdealSheafData
variable {n : ℕ} [NeZero n]

theorem spec_ideal_injective {R : Type} [CommRing R] : Function.Injective (specIdeal (R := R)) := by
  intro I J h
  apply equivOfIsAffine.toOrderIso.injective
  let e := Scheme.ΓSpecIso (CommRingCat.of R)
  have he : (equivOfIsAffine I).map e.hom.hom = (equivOfIsAffine J).map e.hom.hom := h
  have eq := congrArg (Ideal.map e.inv.hom) he
  rw [Ideal.map_map,Ideal.map_map,←CommRingCat.hom_comp,e.hom_inv_id] at eq
  exact (Ideal.map_id _).symm.trans (eq.trans (Ideal.map_id _))

def graphCenter (d : DirectionFactor) : (scheme n).IdealSheafData :=
  (tupleCenter n d).comap (graphTuple n).left

theorem graph_chart_coordinates (i : SchemeChartIndex n) (a : Fin n) :
    (chartMap i ≫ (graphTuple n).left) ≫ (tupleCoord a).left =
      normalizedProjective (fun c => algebraMap _ (ChartRing i)
        (if c then (chartFrame i).a a else (chartFrame i).b a))
        ((chartFrame i).key.1 a) (chart_base_choice i a) := by
  rw [Category.assoc,graph_tuple_projection]
  erw [coordinate_map_chart n a i]
  have h : (factorSystem (.inl a)).entry i = fun c => algebraMap _ (ChartRing i)
      (if c then (chartFrame i).a a else (chartFrame i).b a) := funext (chartPull_base i a)
  unfold projectivePatch normalizedProjective
  congr 5
  exact congrArg (aeval (R := ℚ)) h


theorem graph_center_chart (i : SchemeChartIndex n) (d : DirectionFactor) :
    specIdeal ((graphCenter d).comap (chartMap i)) = directionIdeal i d := by
  let v := fun (a : Fin n) (c : Bool) => algebraMap _ (ChartRing i)
    (if c then (chartFrame i).a a else (chartFrame i).b a)
  rw [graphCenter,←comap_comp]
  let p : fieldBase (ChartRing i) ⟶ (tupleSpace n).left := chartMap i ≫ (graphTuple n).left
  have h := tuple_center_pullback p v (chartFrame i).key.1 (chart_base_choice i)
    (graph_chart_coordinates i) d
  refine h.trans ?_
  unfold directionIdeal
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext c
  cases d <;> simp only [selectDirection,factorValue,directionEntry,rawDirections,padding,v,
    map_mul,map_sub,map_prod,apply_ite (algebraMap (BaseRing n) (ChartRing i)),
    Bool.false_eq_true,↓reduceIte]


omit [NeZero n] in
theorem graph_exceptional_chart (i : SchemeChartIndex n) :
    specIdeal ((exceptionalIdeal n).comap (chartMap i)) =
      Ideal.span {algebraMap _ (ChartRing i) (diagonalEquation i)} := by
  rw [specIdeal,equivOfIsAffine_apply]
  have h := exceptionalIdeal_chartTop i
  change ((exceptionalIdeal n).comap (chartMap i)).ideal
    ⟨⊤,isAffineOpen_top _⟩ = _ at h
  rw [h,Ideal.map_span,Set.image_singleton,exceptionalSection]
  congr 2
  exact congrArg (fun f : CommRingCat.of (ChartRing i) ⟶ CommRingCat.of (ChartRing i) =>
    f.hom (algebraMap _ (ChartRing i) (diagonalEquation i)))
    (Scheme.ΓSpecIso (CommRingCat.of (ChartRing i))).inv_hom_id

theorem graph_center_product (n : ℕ) [NeZero n] :
    graphCenter (n:=n) .diagonal = graphCenter .zero * graphCenter .pole *
      graphCenter .one * exceptionalIdeal n := by
  apply stalk_ideal_ext
  intro t
  obtain ⟨i,y,hy⟩ := (atlas n).cover t
  have h : (graphCenter .diagonal).comap (chartMap i) =
      (graphCenter .zero * graphCenter .pole * graphCenter .one * exceptionalIdeal n).comap
        (chartMap i) := by
    apply spec_ideal_injective
    rw [ideal_comap_mul,ideal_comap_mul,ideal_comap_mul,spec_ideal_mul,spec_ideal_mul,
      spec_ideal_mul,graph_center_chart,graph_center_chart,graph_center_chart,graph_center_chart,
      graph_exceptional_chart,direction_product]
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
