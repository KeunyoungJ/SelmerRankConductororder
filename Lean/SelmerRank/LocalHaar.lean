import SelmerRank.LocalCompactness
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NumberField Classical Topology ENNReal Function

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

instance localIntegersMeasurable (v : FinitePrime K) : MeasurableSpace (LocalIntegers v) :=
  borel _

instance localIntegersBorel (v : FinitePrime K) : BorelSpace (LocalIntegers v) := ⟨rfl⟩

def localHaar (v : FinitePrime K) : Measure (LocalIntegers v) :=
  Measure.addHaarMeasure ⊤

instance localHaar_probability (v : FinitePrime K) : IsProbabilityMeasure (localHaar v) :=
  ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩

instance localHaar_invariant (v : FinitePrime K) : (localHaar v).IsAddHaarMeasure := by
  unfold localHaar
  infer_instance

def localPairHaar (v : FinitePrime K) :
    Measure (LocalIntegers v × LocalIntegers v) :=
  (localHaar v).prod (localHaar v)

instance localPairHaar_probability (v : FinitePrime K) :
    IsProbabilityMeasure (localPairHaar v) := by
  unfold localPairHaar
  infer_instance

theorem localResidue_fiber_open (v : FinitePrime K) (n : ℕ)
    (a : LocalIntegers v ⧸ localResidueIdeal v n) :
    IsOpen ((Ideal.Quotient.mk (localResidueIdeal v n)) ⁻¹' {a}) := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  have he : (Ideal.Quotient.mk (localResidueIdeal v n)) ⁻¹'
        {Ideal.Quotient.mk (localResidueIdeal v n) x} =
      (fun y : LocalIntegers v => (y:LocalField v)) ⁻¹'
        {y : LocalField v | localValuation v (y-(x:LocalField v)) ≤ residueThreshold n} := by
    ext y
    change Ideal.Quotient.mk _ y = Ideal.Quotient.mk _ x ↔ _
    rw [Ideal.Quotient.eq]
    rfl
  rw [he]
  exact (localValuation_ball_open v n x).preimage continuous_subtype_val

theorem localResidue_fiber_mass (v : FinitePrime K) (n : ℕ)
    (a : LocalIntegers v ⧸ localResidueIdeal v n) :
    (localHaar v).real ((Ideal.Quotient.mk (localResidueIdeal v n)) ⁻¹' {a}) =
      1 / primeNorm v^n := by
  let := localResidueQuotient_finite v n
  let := Fintype.ofFinite (LocalIntegers v ⧸ localResidueIdeal v n)
  let r := Ideal.Quotient.mk (localResidueIdeal v n)
  have he (b : LocalIntegers v ⧸ localResidueIdeal v n) :
      (localHaar v).real (r ⁻¹' {b}) = (localHaar v).real (r ⁻¹' {a}) := by
    obtain ⟨d,hd⟩ := Ideal.Quotient.mk_surjective (a-b)
    have hset : r ⁻¹' {b} = (fun x => d+x) ⁻¹' (r ⁻¹' {a}) := by
      ext x
      change r x = b ↔ r (d+x) = a
      rw [map_add,hd,sub_add_eq_add_sub,add_sub_assoc,add_eq_left,sub_eq_zero]
    rw [hset,Measure.real_def,measure_preimage_add]
    rfl
  have hm (b : LocalIntegers v ⧸ localResidueIdeal v n) : MeasurableSet (r ⁻¹' {b}) :=
    (localResidue_fiber_open v n b).measurableSet
  have hD : Pairwise (Disjoint on fun b : LocalIntegers v ⧸ localResidueIdeal v n => r ⁻¹' {b}) :=
    fun _ _ h => (Set.disjoint_singleton.mpr h).preimage _
  have hU : (⋃ b, r ⁻¹' {b}) = univ := by ext x; simp
  have h := measureReal_iUnion_fintype (μ := localHaar v) hD hm
  rw [hU] at h
  simp_rw [he] at h
  simp only [Measure.real_def,measure_univ,ENNReal.toReal_one,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,← Nat.card_eq_fintype_card,localResidueQuotient_card,Nat.cast_pow] at h
  have hq : (primeNorm v)^n ≠ 0 := pow_ne_zero _ (primeNorm_pos v).ne'
  exact (eq_div_iff hq).mpr (by simpa [mul_comm,Measure.real_def,r,primeNorm] using h.symm)

theorem localResidueIdeal_mass (v : FinitePrime K) (n : ℕ) :
    (localHaar v).real (localResidueIdeal v n) = 1 / primeNorm v^n := by
  have he : (localResidueIdeal v n : Set (LocalIntegers v)) =
      (Ideal.Quotient.mk (localResidueIdeal v n)) ⁻¹' {0} := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  rw [he,localResidue_fiber_mass]

theorem localHaar_singleton_null (v : FinitePrime K) (x : LocalIntegers v) :
    localHaar v {x} = 0 := by
  apply (measureReal_eq_zero_iff (μ := localHaar v) (s := {x})).mp
  apply le_antisymm _ measureReal_nonneg
  by_contra! hx
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hx (inv_lt_one_of_one_lt₀ (primeNorm_gt_one v))
  have he := measureReal_mono (μ := localHaar v)
    (show {x} ⊆ Ideal.Quotient.mk (localResidueIdeal v n) ⁻¹'
      {Ideal.Quotient.mk (localResidueIdeal v n) x} from by simp)
  rw [localResidue_fiber_mass,one_div,← inv_pow] at he
  exact (not_lt_of_ge he) hn

instance localHaar_nullSingleton (v : FinitePrime K) : NullSingletonClass (localHaar v) :=
  ⟨localHaar_singleton_null v⟩

end SelmerRank
