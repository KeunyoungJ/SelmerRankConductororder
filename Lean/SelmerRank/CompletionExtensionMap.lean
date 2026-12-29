import SelmerRank.FieldRestrictionH1
import SelmerRank.ContactExtension
import Mathlib.NumberTheory.NumberField.Completion.Ramification

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField.LiesOver

namespace SelmerRank

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (v : FinitePrime F) (w : FinitePrime K) [w.asIdeal.LiesOver v.asIdeal]

def finiteCompletionMap : v.adicCompletion F →+* w.adicCompletion K :=
  (HeightOneSpectrum.adicCompletion.equiv K w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom
      (algebraMap (WithVal (v.valuation F)) (WithVal (w.valuation K)))
      (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver F K v w).continuous).comp
      (HeightOneSpectrum.adicCompletion.equiv F v).toRingHom)

theorem finiteCompletionMap_algebraMap (x : F) :
    finiteCompletionMap v w (algebraMap F (v.adicCompletion F) x) =
      algebraMap K (w.adicCompletion K) (algebraMap F K x) := by
  change (HeightOneSpectrum.adicCompletion.equiv K w).symm
    (UniformSpace.Completion.mapRingHom
      (algebraMap (WithVal (v.valuation F)) (WithVal (w.valuation K)))
      (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver F K v w).continuous
      (UniformSpace.Completion.coeRingHom ((WithVal.equiv (v.valuation F)).symm x))) =
    (HeightOneSpectrum.adicCompletion.equiv K w).symm
      (UniformSpace.Completion.coeRingHom ((WithVal.equiv (w.valuation K)).symm (algebraMap F K x)))
  exact congrArg (fun y => (HeightOneSpectrum.adicCompletion.equiv K w).symm y)
    (UniformSpace.Completion.mapRingHom_coe
      (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver F K v w).continuous
      ((WithVal.equiv (v.valuation F)).symm x))

@[instance_reducible] def finiteCompletionAlgebra : Algebra (v.adicCompletion F) (w.adicCompletion K) :=
  (finiteCompletionMap v w).toAlgebra

theorem finiteCompletionTower :
    letI := finiteCompletionAlgebra v w
    IsScalarTower F (v.adicCompletion F) (w.adicCompletion K) := by
  let := finiteCompletionAlgebra v w
  exact IsScalarTower.of_algebraMap_eq (fun x => (finiteCompletionMap_algebraMap v w x).symm)

end SelmerRank
