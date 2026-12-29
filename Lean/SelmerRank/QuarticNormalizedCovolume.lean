import SelmerRank.QuarticNormalizedCoefficientIdeals
import Mathlib.MeasureTheory.Constructions.Pi

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Module Module.Free Set
open scoped Classical NumberField BigOperators ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def quarticCoefficientLattice (q : QuarticAdelicClass K) : Submodule ℤ (Fin 5→mixedSpace K) :=
  Submodule.pi Set.univ (fun i=>idealLattice K (quarticCoefficientIdeal q i))

def quarticCoefficientBasis (q : QuarticAdelicClass K) :
    Basis (Σ i : Fin 5,ChooseBasisIndex ℤ (quarticCoefficientIdeal q i)) ℝ (Fin 5→mixedSpace K) :=
  Pi.basis (fun i=>fractionalIdealLatticeBasis K (quarticCoefficientIdeal q i))

theorem quarticCoefficientBasis_span (q : QuarticAdelicClass K) :
    Submodule.span ℤ (range (quarticCoefficientBasis q))=quarticCoefficientLattice q := by
  ext x
  rw [quarticCoefficientLattice,Submodule.mem_pi, Basis.mem_span_iff_repr_mem]
  simp only [Set.mem_univ, true_implies]
  simp_rw [←span_idealLatticeBasis,Basis.mem_span_iff_repr_mem]
  simp only [quarticCoefficientBasis,Sigma.forall,Pi.basis_repr]

instance quarticCoefficientLattice_discrete (q : QuarticAdelicClass K) :
    DiscreteTopology (quarticCoefficientLattice q) := by
  rw [←quarticCoefficientBasis_span]
  infer_instance

instance quarticCoefficientLattice_isZLattice (q : QuarticAdelicClass K) :
    IsZLattice ℝ (quarticCoefficientLattice q) := by
  constructor
  rw [←quarticCoefficientBasis_span]
  exact ZSpan.span_top _

theorem quarticCoefficientBasis_domain (q : QuarticAdelicClass K) :
    ZSpan.fundamentalDomain (quarticCoefficientBasis q)=
      Set.pi Set.univ (fun i=>ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K (quarticCoefficientIdeal q i))) := by
  ext x
  rw [ZSpan.mem_fundamentalDomain,Set.mem_pi]
  simp only [quarticCoefficientBasis,Sigma.forall,Pi.basis_repr,Set.mem_univ,true_implies,ZSpan.mem_fundamentalDomain]

theorem quarticCoefficientLattice_mem (q : QuarticAdelicClass K) (x : Fin 5→mixedSpace K) :
    x∈quarticCoefficientLattice q ↔
      ∃ f : BinaryQuartic K,quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel f) ∧
        (fun i=>mixedEmbedding K (f.coeffs i))=x := by
  change (∀ i∈(Set.univ : Set (Fin 5)), x i∈idealLattice K (quarticCoefficientIdeal q i))↔_
  simp only [Set.mem_univ,true_implies,mem_idealLattice]
  constructor
  · intro h
    choose a ha he using h
    refine ⟨BinaryQuartic.ofCoeffs a,?_,?_⟩
    · rw [quarticNormalizedBeta_integral_iff, BinaryQuartic.coeffs_ofCoeffs]
      exact (quarticNormalizedVector_integral_iff q a).mpr ha
    · rw [BinaryQuartic.coeffs_ofCoeffs]
      exact funext he
  · rintro ⟨f,hf,he⟩ i
    refine ⟨f.coeffs i,?_,congrFun he i⟩
    exact (quarticNormalizedVector_integral_iff q f.coeffs).mp
      ((quarticNormalizedBeta_integral_iff q f).mp hf) i

/-- The actual coefficient lattice of each normalized finite adelic
class has exactly the fifth power of the standard scalar covolume. -/
theorem quarticCoefficientLattice_covolume (q : QuarticAdelicClass K) :
    ZLattice.covolume (quarticCoefficientLattice q)=
      (ZLattice.covolume (mixedEmbedding.integerLattice K))^5 := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (Fin 5→mixedSpace K) := Pi.borelSpace
  let : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := inferInstance
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  let : Measure.IsAddHaarMeasure (volume : Measure (Fin 5→mixedSpace K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 5=>(volume : Measure (mixedSpace K)))
  have hfd : IsAddFundamentalDomain (quarticCoefficientLattice q)
      (ZSpan.fundamentalDomain (quarticCoefficientBasis q)) volume := by
    rw [←quarticCoefficientBasis_span]
    exact ZSpan.isAddFundamentalDomain _ _
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ hfd,quarticCoefficientBasis_domain,Measure.real_def,
    volume_pi_pi,ENNReal.toReal_prod]
  have he (i : Fin 5) : (volume (ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K
      (quarticCoefficientIdeal q i)))).toReal =
      (FractionalIdeal.absNorm (quarticCoefficientIdeal q i).val:ℝ)*ZLattice.covolume (mixedEmbedding.integerLattice K) := by
    rw [←Measure.real_def,←ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (fundamentalDomain_idealLattice K (quarticCoefficientIdeal q i)),idealLattice_covolume]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,←Rat.cast_prod,quarticCoefficientIdeal_norm_product,Rat.cast_one,one_mul]
  simp

end SelmerRank
