import SelmerRank.CubicNormalizedCoefficientIdeals
import Mathlib.MeasureTheory.Constructions.Pi

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Module Module.Free Set
open scoped Classical NumberField BigOperators ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def cubicCoefficientLattice (q : CubicAdelicClass K) : Submodule ℤ (Fin 10→mixedSpace K) :=
  Submodule.pi Set.univ (fun i=>idealLattice K (cubicCoefficientIdeal q i))

def cubicCoefficientBasis (q : CubicAdelicClass K) :
    Basis (Σ i : Fin 10,ChooseBasisIndex ℤ (cubicCoefficientIdeal q i)) ℝ (Fin 10→mixedSpace K) :=
  Pi.basis (fun i=>fractionalIdealLatticeBasis K (cubicCoefficientIdeal q i))

theorem cubicCoefficientBasis_span (q : CubicAdelicClass K) :
    Submodule.span ℤ (range (cubicCoefficientBasis q))=cubicCoefficientLattice q := by
  ext x
  rw [cubicCoefficientLattice,Submodule.mem_pi, Basis.mem_span_iff_repr_mem]
  simp only [Set.mem_univ, true_implies]
  simp_rw [←span_idealLatticeBasis,Basis.mem_span_iff_repr_mem]
  simp only [cubicCoefficientBasis,Sigma.forall,Pi.basis_repr]

instance cubicCoefficientLattice_discrete (q : CubicAdelicClass K) :
    DiscreteTopology (cubicCoefficientLattice q) := by
  rw [←cubicCoefficientBasis_span]
  infer_instance

instance cubicCoefficientLattice_isZLattice (q : CubicAdelicClass K) :
    IsZLattice ℝ (cubicCoefficientLattice q) := by
  constructor
  rw [←cubicCoefficientBasis_span]
  exact ZSpan.span_top _

theorem cubicCoefficientBasis_domain (q : CubicAdelicClass K) :
    ZSpan.fundamentalDomain (cubicCoefficientBasis q)=
      Set.pi Set.univ (fun i=>ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K (cubicCoefficientIdeal q i))) := by
  ext x
  rw [ZSpan.mem_fundamentalDomain,Set.mem_pi]
  simp only [cubicCoefficientBasis,Sigma.forall,Pi.basis_repr,Set.mem_univ,true_implies,ZSpan.mem_fundamentalDomain]

theorem cubicCoefficientLattice_mem (q : CubicAdelicClass K) (x : Fin 10→mixedSpace K) :
    x∈cubicCoefficientLattice q ↔
      ∃ f : TernaryCubic K,cubicAdelicIntegral (cubicAdelicNormalizedBeta q • cubicAdelicModel f) ∧
        (fun i=>mixedEmbedding K (f.coordinates i))=x := by
  change (∀ i∈(Set.univ : Set (Fin 10)), x i∈idealLattice K (cubicCoefficientIdeal q i))↔_
  simp only [Set.mem_univ,true_implies,mem_idealLattice]
  constructor
  · intro h
    choose a ha he using h
    refine ⟨TernaryCubic.ofCoordinates a,?_,?_⟩
    · rw [cubicNormalizedBeta_integral_iff, TernaryCubic.coordinates_ofCoordinates]
      exact (cubicNormalizedVector_integral_iff q a).mpr ha
    · rw [TernaryCubic.coordinates_ofCoordinates]
      exact funext he
  · rintro ⟨f,hf,he⟩ i
    refine ⟨f.coordinates i,?_,congrFun he i⟩
    exact (cubicNormalizedVector_integral_iff q f.coordinates).mp
      ((cubicNormalizedBeta_integral_iff q f).mp hf) i

/-- The actual coefficient lattice of each normalized finite adelic
class has exactly the tenth power of the standard scalar covolume. -/
theorem cubicCoefficientLattice_covolume (q : CubicAdelicClass K) :
    ZLattice.covolume (cubicCoefficientLattice q)=
      (ZLattice.covolume (mixedEmbedding.integerLattice K))^10 := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (Fin 10→mixedSpace K) := Pi.borelSpace
  let : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := inferInstance
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : SigmaFinite (volume : Measure (mixedSpace K)) := inferInstance
  let : Measure.IsAddHaarMeasure (volume : Measure (Fin 10→mixedSpace K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 10=>(volume : Measure (mixedSpace K)))
  have hfd : IsAddFundamentalDomain (cubicCoefficientLattice q)
      (ZSpan.fundamentalDomain (cubicCoefficientBasis q)) volume := by
    rw [←cubicCoefficientBasis_span]
    exact ZSpan.isAddFundamentalDomain _ _
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ hfd,cubicCoefficientBasis_domain,Measure.real_def,
    volume_pi_pi,ENNReal.toReal_prod]
  have he (i : Fin 10) : (volume (ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K
      (cubicCoefficientIdeal q i)))).toReal =
      (FractionalIdeal.absNorm (cubicCoefficientIdeal q i).val:ℝ)*ZLattice.covolume (mixedEmbedding.integerLattice K) := by
    rw [←Measure.real_def,←ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (fundamentalDomain_idealLattice K (cubicCoefficientIdeal q i)),idealLattice_covolume]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,←Rat.cast_prod,cubicCoefficientIdeal_norm_product,Rat.cast_one,one_mul]
  simp

end SelmerRank
