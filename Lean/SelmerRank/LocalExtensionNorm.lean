import SelmerRank.QuadraticNormComparison
import SelmerRank.QuadraticTraceAllPlaces

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open WeierstrassCurve NumberField
open scoped Classical NumberField.LiesOver

namespace SelmerRank

section Primitive

variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    (d : Fˣ) (r : E) (hr : r^2=algebraMap F E (d:F))
    (hgen : Algebra.adjoin F ({r}:Set E)=⊤)

include hr hgen in
theorem primitiveQuadratic_isGalois : IsGalois F E := by
  by_cases h : ∀ t : F, t^2 ≠ (d:F)
  · exact IsGalois.of_algEquiv (primitiveQuadraticEquiv d r hr hgen h)
  · obtain ⟨t,ht⟩ := not_forall.mp h
    exact IsGalois.of_algEquiv (primitiveQuadraticSplitEquiv d r hr hgen t (not_not.mp ht))

omit [CharZero F] in
include hr hgen in
theorem primitiveQuadratic_finrank_dvd_two : Module.finrank F E ∣ 2 := by
  by_cases h : ∀ t : F, t^2 ≠ (d:F)
  · rw [← (primitiveQuadraticEquiv d r hr hgen h).toLinearEquiv.finrank_eq,quadraticField_finrank]
  · obtain ⟨t,ht⟩ := not_forall.mp h
    rw [← (primitiveQuadraticSplitEquiv d r hr hgen t (not_not.mp ht)).toLinearEquiv.finrank_eq,
      Module.finrank_self]
    exact one_dvd _

end Primitive

section Completions

variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ r : K, r^2 ≠ (d:K))
local notation "LQ" => QuadraticField d h

/-- At each finite place, the local norm index is the dimension of
the actual norm quotient from a completion of the quadratic field. -/
theorem finiteTwistNormIndex_completion [NumberField LQ]
    (A : IsoClass K) (v : FinitePrime K) (w : FinitePrime LQ)
    [w.asIdeal.LiesOver v.asIdeal] :
    let F := v.adicCompletion K
    let E := w.adicCompletion LQ
    letI : Algebra F E := finiteCompletionAlgebra v w
    letI : FiniteDimensional F E := finiteCompletionFinite v w
    letI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    ∃ (hG : IsGalois F E) (hdeg : Module.finrank F E ∣ 2),
      finiteTwistNormIndex A d v = (letI := hG; extensionNormDimension (localClassCurve v A) hdeg) := by
  dsimp only
  let F := v.adicCompletion K
  let E := w.adicCompletion LQ
  let : Algebra F E := finiteCompletionAlgebra v w
  let : IsScalarTower K F E := finiteCompletionTower v w
  let : FiniteDimensional F E := finiteCompletionFinite v w
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let r := algebraMap LQ E (quadraticRoot d h)
  have hr : r^2=algebraMap F E (finiteUnitsMap v d:F) := by
    dsimp [r,finiteUnitsMap]
    rw [← map_pow,quadraticRoot_sq,← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have hgen : Algebra.adjoin F ({r}:Set E)=⊤ :=
    finiteCompletion_generated v w (quadraticRoot d h) (AdjoinRoot.adjoinRoot_eq_top (f:=quadraticPolynomial d))
  let : IsGalois F E := primitiveQuadratic_isGalois (finiteUnitsMap v d) r hr hgen
  exact ⟨inferInstance,primitiveQuadratic_finrank_dvd_two (finiteUnitsMap v d) r hr hgen,
    localNormIndex_eq_extensionNormDimension (localClassCurve v A) (finiteUnitsMap v d) r hr hgen _⟩

/-- The same statement at infinity, including a real place becoming complex. -/
theorem archTwistNormIndex_completion [NumberField LQ]
    (A : IsoClass K) (v : InfinitePlace K) (w : InfinitePlace LQ)
    [w.LiesOver v] :
    let F := v.Completion
    let E := w.Completion
    letI : FiniteDimensional F E := infiniteCompletionFinite_of_primitive v w (quadraticRoot d h)
      (AdjoinRoot.adjoinRoot_eq_top (f:=quadraticPolynomial d))
    letI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    ∃ (hG : IsGalois F E) (hdeg : Module.finrank F E ∣ 2),
      archTwistNormIndex A d v = (letI := hG; extensionNormDimension ((shortCurve A.out)⁄F) hdeg) := by
  dsimp only
  let F := v.Completion
  let E := w.Completion
  let : IsScalarTower K LQ E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : FiniteDimensional F E := infiniteCompletionFinite_of_primitive v w (quadraticRoot d h)
    (AdjoinRoot.adjoinRoot_eq_top (f:=quadraticPolynomial d))
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let r := algebraMap LQ E (quadraticRoot d h)
  have hr : r^2=algebraMap F E (archUnitsMap v d:F) := by
    change (algebraMap LQ E (quadraticRoot d h))^2 = algebraMap F E (algebraMap K F (d:K))
    rw [← map_pow,quadraticRoot_sq,← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have hgen : Algebra.adjoin F ({r}:Set E)=⊤ :=
    infiniteCompletion_generated v w (quadraticRoot d h) (AdjoinRoot.adjoinRoot_eq_top (f:=quadraticPolynomial d))
  let : IsGalois F E := primitiveQuadratic_isGalois (archUnitsMap v d) r hr hgen
  exact ⟨inferInstance,primitiveQuadratic_finrank_dvd_two (archUnitsMap v d) r hr hgen,
    localNormIndex_eq_extensionNormDimension ((shortCurve A.out)⁄F) (archUnitsMap v d) r hr hgen _⟩

end Completions
end SelmerRank
