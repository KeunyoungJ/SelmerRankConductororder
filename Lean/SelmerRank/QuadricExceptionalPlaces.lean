import SelmerRank.QuadricSingularMass
import SelmerRank.ConductorProduct

set_option autoImplicit false
noncomputable section
open IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem residue_int_eq_zero_iff (v : FinitePrime K) (m : ℤ) :
    (m : LocalResidue v)=0 ↔ (m:𝓞 K)∈v.asIdeal := by
  have h := IsLocalRing.residue_eq_zero_iff (m : LocalIntegers v)
  rw [map_intCast] at h
  rw [h,← not_iff_not,IsLocalRing.notMem_maximalIdeal,
    adicCompletionIntegers.isUnit_iff_valued_eq_one]
  have he : ((m:LocalIntegers v):LocalField v) =
      (algebraMap K (LocalField v)) (algebraMap (𝓞 K) K (m:𝓞 K)) := by simp
  rw [he]
  change localValuation v (algebraMap K (LocalField v) (algebraMap (𝓞 K) K (m:𝓞 K)))=1 ↔ _
  rw [localValuation_algebraMap,valuation_eq_one_iff_notMem]

def quadricResultantPlaces (K : Type) [Field K] [NumberField K] : Finset (FinitePrime K) :=
  (show {v : FinitePrime K | (quadricSquarefreeIntegerResultant:𝓞 K)∈v.asIdeal}.Finite from by
    have h : Ideal.span {((quadricSquarefreeIntegerResultant:ℤ):𝓞 K)}≠⊥ :=
      Ideal.span_singleton_eq_bot.not.mpr (Int.cast_ne_zero.mpr quadricSquarefreeIntegerResultant_ne_zero)
    exact (Ideal.finite_factors h).subset fun v hv=>
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hv)).toFinset

def quadricExceptionalPlaces (K : Type) [Field K] [NumberField K] : Finset (FinitePrime K) :=
  wildPlaces K ∪ quadricResultantPlaces K

theorem quadricExceptionalPlaces_iff (v : FinitePrime K) :
    v∉quadricExceptionalPlaces K ↔
      (6:𝓞 K)∉v.asIdeal ∧ (quadricSquarefreeIntegerResultant:LocalResidue v)≠0 := by
  unfold quadricExceptionalPlaces quadricResultantPlaces
  rw [Finset.mem_union,not_or,mem_wildPlaces,Set.Finite.mem_toFinset]
  exact and_congr_right fun _=> (not_congr (residue_int_eq_zero_iff v _)).symm

end SelmerRank
