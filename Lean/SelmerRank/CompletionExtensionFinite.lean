import SelmerRank.CompletionExtensionMap
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField.LiesOver

namespace SelmerRank
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (v : FinitePrime F) (w : FinitePrime K) [w.asIdeal.LiesOver v.asIdeal]

theorem finiteCompletionMap_continuous : Continuous (finiteCompletionMap v w) := by
  rw [(HeightOneSpectrum.adicCompletion.isUniformInducing_toCompletion K w).isInducing.continuous_iff]
  change Continuous (UniformSpace.Completion.map
    (algebraMap (WithVal (v.valuation F)) (WithVal (w.valuation K))) ∘
    HeightOneSpectrum.adicCompletion.toCompletion)
  exact UniformSpace.Completion.continuous_map.comp
    (HeightOneSpectrum.adicCompletion.isUniformInducing_toCompletion F v).isInducing.continuous

theorem finiteCompletionContinuousSMul :
    letI := finiteCompletionAlgebra v w
    ContinuousSMul (v.adicCompletion F) (w.adicCompletion K) := by
  let := finiteCompletionAlgebra v w
  constructor
  change Continuous (fun p : v.adicCompletion F × w.adicCompletion K =>
    finiteCompletionMap v w p.1*p.2)
  exact ((finiteCompletionMap_continuous v w).comp continuous_fst).mul continuous_snd

/-- The actual extension of finite completions is finite dimensional.
The Mathlib instance uses the dense image of the global field via the
scalar-extended tensor product and closedness of finite dimensional subspaces. -/
theorem finiteCompletionFinite :
    letI := finiteCompletionAlgebra v w
    Module.Finite (v.adicCompletion F) (w.adicCompletion K) := by
  let := finiteCompletionAlgebra v w
  let : IsScalarTower F (v.adicCompletion F) (w.adicCompletion K) := finiteCompletionTower v w
  let : ContinuousSMul (v.adicCompletion F) (w.adicCompletion K) := finiteCompletionContinuousSMul v w
  infer_instance

end SelmerRank
