import SelmerRank.HigherArchInput
import SelmerRank.HigherArchRing

/-! Recover each place of the full matrix coordinate chart from mixed
coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart CubicWeilArch CubicWeilUnfold HigherWeilDerivative
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K] {d m n : ℕ}

theorem torus_chart_map {F G : Type} [NontriviallyNormedField F] [NontriviallyNormedField G]
    (P : TorusFormula d m n) (f : F →+* G) (x : Axis d → F) :
    f ∘ P.chart x = P.chart (f ∘ x) := by
  unfold TorusFormula.chart
  rw [torusCoord_map,P.A_map,P.B_map,map_mul,map_pow,map_inv₀,map_inv₀,P.den_map]
  rfl

theorem input_eval (P : TorusFormula d m n) (v : InfinitePlace K) (x : Axis d → mixedSpace K) :
    archEval v ∘ inputChart P x = P.chart (archEval v ∘ x) := by
  by_cases hv : v.IsReal
  · let f := (Completion.ringEquivRealOfIsReal hv).symm.toRingHom
    let u := (placeEquiv K (Axis d) x).1 ⟨v,hv⟩
    have he : archEval v ∘ x = f ∘ u := by
      funext i
      rw [Function.comp_apply,archEval_apply,archCompletionOfMixed,dite_eq_left hv]
      rfl
    rw [he,←torus_chart_map]
    funext i
    rw [Function.comp_apply,archEval_apply,archCompletionOfMixed,dite_eq_left hv]
    rfl
  · let h := not_isReal_iff_isComplex.mp hv
    let f := (Completion.ringEquivComplexOfIsComplex h).symm.toRingHom
    let u := (placeEquiv K (Axis d) x).2 ⟨v,h⟩
    have he : archEval v ∘ x = f ∘ u := by
      funext i
      rw [Function.comp_apply,archEval_apply,archCompletionOfMixed,dite_eq_right hv]
      rfl
    rw [he,←torus_chart_map]
    funext i
    rw [Function.comp_apply,archEval_apply,archCompletionOfMixed,dite_eq_right hv]
    rfl


def inputRows (P : TorusFormula d m n) (a : mixedSpace K) (t : Fin d → mixedSpace K)
    (b : mixedSpace K) :=
  blockRows P.index (inputChart P (Sum.elim t ![a,b]))

theorem input_rows (P : TorusFormula d m n) (a : mixedSpace K) (t : Fin d → mixedSpace K)
    (b : mixedSpace K) (v : InfinitePlace K) :
    let r := archEval v ∘ t
    let x := archEval v a
    let y := archEval v b
    (inputRows P a t b).1 v = y⁻¹ ^ 2 • (diagonal (fun i => if i.val = 0 then x * (P.den r)⁻¹ else 1) *
      P.A r) ∧ (inputRows P a t b).2 v = y • P.B r := by
  have h := input_eval P v (Sum.elim t ![a,b])
  let z := inputChart P (Sum.elim t ![a,b])
  have he : archEval v ∘ z = torusCoord P.index (archEval v a * (P.den (archEval v ∘ t))⁻¹)
      (archEval v b) ((archEval v b)⁻¹ ^ 2) (P.A (archEval v ∘ t)) (P.B (archEval v ∘ t)) := h
  dsimp only
  constructor <;> funext i j
  · change mixedTuple (z (P.index.symm (.inl (i,j)))) v = _
    have hv := congrFun he (P.index.symm (.inl (i,j)))
    simp only [torusCoord,packBlock,P.index.apply_symm_apply,Sum.elim_inl,Function.comp_apply] at hv
    exact hv
  · change mixedTuple (z (P.index.symm (.inr (i,j)))) v = _
    have hv := congrFun he (P.index.symm (.inr (i,j)))
    simp only [torusCoord,packBlock,P.index.apply_symm_apply,Sum.elim_inr,Function.comp_apply] at hv
    exact hv

end SelmerRank.HigherSiegel
