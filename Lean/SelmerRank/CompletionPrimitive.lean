import SelmerRank.CompletionExtensionFinite
import SelmerRank.QuadraticExtension
import Mathlib.NumberTheory.NumberField.Completion.LiesOverInstances

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField.LiesOver Valued

namespace SelmerRank

section DenseAdjoin
variable {K L F E : Type} [Field K] [Field L] [Algebra K L]
    [NontriviallyNormedField F] [CompleteSpace F] [Field E]
    [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
    [Algebra K F] [Algebra F E] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E] [IsScalarTower K F E] [ContinuousSMul F E]

/-- A primitive element of a dense field extension remains a generator
after scalar extension to a complete local field. -/
theorem dense_adjoin_eq_top (r : L) (hgen : Algebra.adjoin K ({r}:Set L) = ⊤)
    (hint : IsIntegral F (algebraMap L E r)) (hdense : DenseRange (algebraMap L E)) :
    Algebra.adjoin F ({algebraMap L E r}:Set E) = ⊤ := by
  let A := Algebra.adjoin F ({algebraMap L E r}:Set E)
  let : Module.Finite F A := Algebra.finite_adjoin_simple_of_isIntegral hint
  have hclosed : IsClosed (A : Set E) := A.toSubmodule.closed_of_finiteDimensional
  have hmap : Set.range (algebraMap L E) ⊆ A := by
    have hsm : Algebra.adjoin K ({algebraMap L E r}:Set E) ≤ A.restrictScalars K :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Algebra.subset_adjoin (Set.mem_singleton _)))
    have h := Algebra.adjoin_algebraMap (R:=K) (S:=L) E ({r}:Set L)
    rw [Set.image_singleton,hgen] at h
    rintro _ ⟨x,rfl⟩
    apply hsm
    rw [h]
    exact ⟨x,by simp,rfl⟩
  have hall := closure_minimal hmap hclosed
  rw [hdense.closure_range] at hall
  exact top_unique (fun x _ => hall (Set.mem_univ x))

end DenseAdjoin

section Finite
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (v : FinitePrime K) (w : FinitePrime L) [w.asIdeal.LiesOver v.asIdeal]

/-- A primitive element generates the actual finite completion extension. -/
theorem finiteCompletion_generated (r : L) (hr : Algebra.adjoin K ({r}:Set L) = ⊤) :
    letI := finiteCompletionAlgebra v w
    Algebra.adjoin (v.adicCompletion K) ({algebraMap L (w.adicCompletion L) r}:Set (w.adicCompletion L)) = ⊤ := by
  let := finiteCompletionAlgebra v w
  let : IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) := finiteCompletionTower v w
  let : ContinuousSMul (v.adicCompletion K) (w.adicCompletion L) := finiteCompletionContinuousSMul v w
  let : Module.Finite (v.adicCompletion K) (w.adicCompletion L) := finiteCompletionFinite v w
  exact dense_adjoin_eq_top (K:=K) (F:=v.adicCompletion K) (E:=w.adicCompletion L) r hr
    (Algebra.IsIntegral.isIntegral _) (w.denseRange_algebraMap L)

end Finite

theorem quadraticNumberField {K : Type} [Field K] [NumberField K] (d : Kˣ)
    (h : ∀ r : K, r^2 ≠ (d:K)) : NumberField (QuadraticField d h) :=
  NumberField.of_module_finite K (QuadraticField d h)

end SelmerRank
