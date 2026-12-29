import SelmerRank.RepresentationWeightTail
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Pi

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {r : ℕ}

abbrev LocalVectorChange (v : FinitePrime K) (r : ℕ) :=
  (Fin r→LocalField v) ≃L[LocalField v] (Fin r→LocalField v)

/-- Pull back the standard completion lattice by the actual invertible
local linear action. -/
abbrev TwistedLocalVectors (v : FinitePrime K) (β : LocalVectorChange v r) :=
  {x : Fin r→LocalField v // ∀ i,β x i∈v.adicCompletionIntegers K}

instance twistedLocalVectorsMeasurable (v : FinitePrime K) (β : LocalVectorChange v r) :
    MeasurableSpace (TwistedLocalVectors v β) := borel _

instance twistedLocalVectorsBorel (v : FinitePrime K) (β : LocalVectorChange v r) :
    BorelSpace (TwistedLocalVectors v β) := ⟨rfl⟩

def twistedLocalEquiv (v : FinitePrime K) (β : LocalVectorChange v r) :
    (Fin r→LocalIntegers v) ≃ᵐ TwistedLocalVectors v β where
  toFun x := ⟨β.symm (fun i=>(x i:LocalField v)),by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact fun i=>(x i).property⟩
  invFun x := fun i=>⟨β x.val i,x.property i⟩
  left_inv x := by
    funext i
    apply Subtype.ext
    exact congrFun (ContinuousLinearEquiv.apply_symm_apply β (fun i=>(x i:LocalField v))) i
  right_inv x := by
    apply Subtype.ext
    exact ContinuousLinearEquiv.symm_apply_apply β x.val
  measurable_toFun := by
    apply Continuous.measurable
    apply Continuous.subtype_mk
    exact β.symm.continuous.comp (continuous_pi (fun i=>continuous_subtype_val.comp (continuous_apply i)))
  measurable_invFun := Measurable.of_eval fun i=>by
    apply Continuous.measurable
    apply Continuous.subtype_mk
    exact (continuous_apply i).comp (β.continuous.comp continuous_subtype_val)

abbrev TwistedAdelicVectors (β : ∀ v : FinitePrime K,LocalVectorChange v r) :=
  ∀ v,TwistedLocalVectors v (β v)

def twistedVectorEquiv (β : ∀ v : FinitePrime K,LocalVectorChange v r) :
    AdelicVectors K r ≃ᵐ TwistedAdelicVectors β :=
  MeasurableEquiv.piCongrRight (fun v=>twistedLocalEquiv v (β v))

def twistedVectorLaw (β : ∀ v : FinitePrime K,LocalVectorChange v r) :
    Measure (TwistedAdelicVectors β) :=
  Measure.map (twistedVectorEquiv β) (vectorLaw K r)

theorem twistedVectorLaw_integral (β : ∀ v : FinitePrime K,LocalVectorChange v r)
    (f : TwistedAdelicVectors β→ℝ≥0∞) :
    (∫⁻ z,f z ∂twistedVectorLaw β)=∫⁻ x,f (twistedVectorEquiv β x) ∂vectorLaw K r :=
  lintegral_map_equiv f (twistedVectorEquiv β)

theorem twistedVectorLaw_probability (β : ∀ v : FinitePrime K,LocalVectorChange v r) :
    IsProbabilityMeasure (twistedVectorLaw β) := by
  constructor
  rw [twistedVectorLaw,Measure.map_apply (twistedVectorEquiv β).measurable MeasurableSet.univ,
    Set.preimage_univ]
  unfold vectorLaw
  exact measure_univ

variable {n e : ℕ} (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K))

/-- Transport the very same signed record tail to every twisted
completion using the standard probability measure on its transported
coordinates. No independence of the record-dependent Ψ is required. -/
theorem twistedActualRecordWeight_tail (hn : 0<n) (he : 0<e)
    (β : ∀ v : FinitePrime K,LocalVectorChange v (n+1)) (Y : ℝ) (hY : 0<Y)
    (w : AdelicVectors K (n+1)→FinitePrime K→ℝ)
    (Ψ : AdelicVectors K (n+1)→Finset (FinitePrime K)→ℝ)
    (hw : ∀ x v,|w x v|≤1) (hΨ : ∀ x J,|Ψ x J|≤1) :
    (∫⁻ z,D.weightError S Y (signedRecordWeight S w Ψ) ((twistedVectorEquiv β).symm z)
      ∂twistedVectorLaw β) ≤
      ENNReal.ofReal ((∑' I,D.weightedRecordMass S I)/Y^(1/(4*e):ℝ)) := by
  rw [twistedVectorLaw_integral]
  simp only [MeasurableEquiv.symm_apply_apply]
  exact D.signedIntegral_tail S hn he Y hY _ (signedRecordWeight_abs S w Ψ hw hΨ)

end SelmerRank.HomogeneousDiscriminant
