import SelmerRank.CompletionPlaceExistence
import SelmerRank.HigherKramerCard

/-! Realize a nonsplit local quadratic extension by completing the
global field defined by the same parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open NumberField
open scoped Classical NumberField NumberField.LiesOver
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v

theorem kramer_completion (d : Kˣ) (hg : ∀ x : K, x^2 ≠ d.val)
    (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    [NumberField (QuadraticField d hg)] (w : FinitePrime (QuadraticField d hg))
    [w.asIdeal.LiesOver v.asIdeal] :
    letI := finiteCompletionAlgebra v w
    Nonempty (QuadraticField (finiteUnitsMap v d) h ≃ₐ[F] LocalField w) := by
  let E := QuadraticField d hg
  let L := QuadraticField (finiteUnitsMap v d) h
  let := finiteCompletionAlgebra v w
  let r := quadraticRoot d hg
  let z := algebraMap E (LocalField w) r
  let i := Algebra.ofId F (LocalField w)
  have hz : (quadraticPolynomial (finiteUnitsMap v d)).eval₂ i z = 0 := by
    rw [quadraticPolynomial,Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
      Polynomial.eval₂_C,sub_eq_zero]
    rw [show z = algebraMap E (LocalField w) r from rfl,←map_pow,quadraticRoot_sq]
    exact (finiteCompletionMap_algebraMap v w d.val).symm
  let f : L →ₐ[F] LocalField w := AdjoinRoot.liftAlgHom _ i z hz
  refine ⟨AlgEquiv.ofBijective f ⟨f.injective,?_⟩⟩
  have he : Algebra.adjoin F ({z}:Set (LocalField w)) ≤ f.range :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨quadraticRoot _ h,AdjoinRoot.lift_root hz⟩)
  have hu : Algebra.adjoin K ({r}:Set E) = ⊤ := AdjoinRoot.adjoinRoot_eq_top
  rw [finiteCompletion_generated v w r hu] at he
  exact fun x => he (show x ∈ (⊤ : Subalgebra F (LocalField w)) from trivial)

end SelmerRank.HigherRecord

