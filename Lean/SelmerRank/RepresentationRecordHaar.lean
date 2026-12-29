import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import SelmerRank.HomogeneousDiscriminantSeries
import SelmerRank.RawPairHaarIntegral
import SelmerRank.RepresentationBadIdealSieve
import SelmerRank.TernaryCubicDiscriminantNormalization
import SelmerRank.PfaffianLocalSeries
import SelmerRank.IdealMultiplicityCounts
import SelmerRank.RecordSieve

/-! A product Haar majorant for the signed ideal expansion.
Record all positive exponents on the fixed finite set.
Elsewhere record only exponents ≥ 2, including smooth reductions. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open MeasureTheory Set
open scoped Classical NumberField ENNReal

namespace SelmerRank.HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)
variable {K : Type} [Field K] [NumberField K] (S : Finset (FinitePrime K))

def recordRegion (v : FinitePrime K) (j : ℕ) : Set (Fin (n+1) → LocalIntegers v) :=
  if v ∈ S ∨ 2 ≤ j then D.deepRegion v j else ∅

theorem recordRegion_measurable (v : FinitePrime K) (j : ℕ) :
    MeasurableSet (D.recordRegion S v j) := by
  unfold recordRegion
  split
  · exact D.deepRegion_measurable v j
  · exact MeasurableSet.empty

def recordMass (v : FinitePrime K) (j : ℕ) : ℝ :=
  2 * (localVectorHaar v (n+1)).real (D.recordRegion S v j)

theorem recordMass_nonneg (v : FinitePrime K) (j : ℕ) : 0 ≤ D.recordMass S v j :=
  mul_nonneg (by norm_num) measureReal_nonneg

theorem recordLocal (he : 0 < e) (v : FinitePrime K) :
    Summable (representationWeightedMass e (D.recordMass S) v) := by
    have hq := primeNorm_pos v
    apply representationWeightedMass_summable e
      (2 * ((e:ℝ)*primeNorm v^((D.leadingOrder v:ℝ)/e))) (by exact_mod_cast he)
      (by positivity) _ _ (D.recordMass_nonneg S v)
    intro j
    rw [recordMass,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    have h : D.recordRegion S v j ⊆ D.deepRegion v j := by
      unfold recordRegion
      split
      · exact Subset.rfl
      · exact empty_subset _
    exact (measureReal_mono h (measure_ne_top _ _)).trans (D.deepMass_global_bound he v j)

theorem recordPrime (hn : 0 < n) (he : 0 < e) :
    Summable (representationValuationTail e (D.recordMass S)) := by
    let C := (e:ℝ)*(D.resultantPolynomial.totalDegree+1)+(n+1)*e
    apply representationValuationTail_summable e (2*C) (by exact_mod_cast he)
      (by unfold C; positivity) _ (D.recordMass_nonneg S) (S ∪ D.exceptionalPlaces K)
    intro v hv j
    obtain ⟨hs,hv⟩ := not_or.mp (mt Finset.mem_union.mpr hv)
    have hr : D.recordRegion S v (j+1) ⊆ D.badRegion v (j+1) := by
      unfold recordRegion badRegion
      split
      · rename_i h
        have hj := h.resolve_left hs
        rw [ite_eq_right (fun hbad => (by omega : j+1 ≠ 1) hbad.2)]
      · exact empty_subset _
    have hq := primeNorm_pos v
    calc
      _ ≤ 2 * representationWeightedMass e D.badMass v (j+1) := by
        rw [representationWeightedMass,recordMass,representationWeightedMass,badMass,
          mul_left_comm _ (2:ℝ)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (measureReal_mono hr (measure_ne_top _ _)) (by positivity)) (by norm_num)
      _ ≤ _ := (mul_le_mul_of_nonneg_left (D.badMass_good_weighted_bound hn he v hv j)
        (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by dsimp [C]; ring)

theorem recordSeries_summable (hn : 0 < n) (he : 0 < e) :
    Summable (fun I : NonzeroIntegralIdeal K =>
      (I.val.absNorm:ℝ)^(1/(4*e):ℝ) * representationIdealMass (D.recordMass S) I) := by
  apply representationIdealSeries_summable e (D.recordMass S) (D.recordMass_nonneg S)
  · exact D.recordLocal S he
  · exact D.recordPrime S hn he

abbrev AdelicVectors (K : Type) [Field K] [NumberField K] (r : ℕ) :=
  (v : FinitePrime K) → Fin r → LocalIntegers v

def vectorLaw (K : Type) [Field K] [NumberField K] (r : ℕ) : Measure (AdelicVectors K r) :=
  Measure.infinitePi (fun v => localVectorHaar v r)

def recordEvent (I : NonzeroIntegralIdeal K) : Set (AdelicVectors K (n+1)) :=
  (idealPrimeSupport I : Set (FinitePrime K)).pi
    (fun v => D.recordRegion S v (idealPrimeMultiplicity I v))

theorem recordEvent_measurable (I : NonzeroIntegralIdeal K) : MeasurableSet (D.recordEvent S I) :=
  MeasurableSet.pi (idealPrimeSupport I).countable_toSet (fun v _ => D.recordRegion_measurable S v _)

def recordCost (I : NonzeroIntegralIdeal K) (x : AdelicVectors K (n+1)) : ℝ≥0∞ :=
  (D.recordEvent S I).indicator (fun _ => (2:ℝ≥0∞)^(idealPrimeSupport I).card) x

theorem recordCost_integral (I : NonzeroIntegralIdeal K) :
    (∫⁻ x, D.recordCost S I x ∂vectorLaw K (n+1)) =
      ENNReal.ofReal (representationIdealMass (D.recordMass S) I) := by
  have h (v : FinitePrime K) (_ : v ∈ idealPrimeSupport I) :
      MeasurableSet (D.recordRegion S v (idealPrimeMultiplicity I v)) :=
    D.recordRegion_measurable S v _
  unfold recordCost
  rw [lintegral_indicator_const (D.recordEvent_measurable S I),vectorLaw,recordEvent,
    Measure.infinitePi_pi _ h,representationIdealMass,
    ENNReal.ofReal_prod_of_nonneg (fun v _ => D.recordMass_nonneg S v _)]
  rw [← Finset.prod_const,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  rw [recordMass,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
    Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]


def weightedRecordMass (I : NonzeroIntegralIdeal K) : ℝ :=
  (I.val.absNorm:ℝ)^(1/(4*e):ℝ) * representationIdealMass (D.recordMass S) I

theorem weightedRecordMass_nonneg (I : NonzeroIntegralIdeal K) :
    0 ≤ D.weightedRecordMass S I :=
  mul_nonneg (by positivity) (Finset.prod_nonneg (fun v _ => D.recordMass_nonneg S v _))

def discarded (Y : ℝ) (I : NonzeroIntegralIdeal K) (x : AdelicVectors K (n+1)) : ℝ≥0∞ :=
  if Y < (I.val.absNorm:ℝ) then D.recordCost S I x else 0

/-- The upper integral works even for a pointwise bounded error with no
measurability proof. Its majorant is a sum of measurable cylinders. -/
theorem integral_tail (hn : 0 < n) (he : 0 < e) (Y : ℝ) (hY : 0 < Y)
    (err : AdelicVectors K (n+1) → ℝ≥0∞)
    (h : ∀ᵐ x ∂vectorLaw K (n+1), err x ≤ ∑' I, D.discarded S Y I x) :
    (∫⁻ x, err x ∂vectorLaw K (n+1)) ≤
      ENNReal.ofReal ((∑' I, D.weightedRecordMass S I) / Y^(1/(4*e):ℝ)) := by
  let := finitePrime_countable (K:=K)
  have : Countable (NonzeroIntegralIdeal K) := Function.Injective.countable idealExponentList_injective
  have hm (I : NonzeroIntegralIdeal K) : Measurable (D.discarded S Y I) := by
    unfold discarded
    by_cases hI : Y < (I.val.absNorm:ℝ)
    · simp only [ite_eq_left hI,recordCost]
      exact measurable_const.indicator (D.recordEvent_measurable S I)
    · simp only [ite_eq_right hI]
      exact measurable_const
  apply (lintegral_mono_ae h).trans
  rw [lintegral_tsum (fun i => (hm i).aemeasurable),←tsum_div_const,
    ENNReal.ofReal_tsum_of_nonneg
      (fun I => div_nonneg (D.weightedRecordMass_nonneg S I) (Real.rpow_pos_of_pos hY _).le)
      ((D.recordSeries_summable S hn he).div_const _)]
  apply ENNReal.tsum_le_tsum
  intro I
  unfold discarded
  by_cases hI : Y < (I.val.absNorm:ℝ)
  · simp only [ite_eq_left hI]
    rw [D.recordCost_integral]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hY _),mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hY.le hI.le (by positivity))
      (Finset.prod_nonneg (fun v _ => D.recordMass_nonneg S v _))
  · simp [hI]

def RecordTailBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 0 < Y → ∀ err : AdelicVectors K (n+1) → ℝ≥0∞,
    (∀ᵐ x ∂vectorLaw K (n+1), err x ≤ ∑' I, D.discarded S Y I x) →
      (∫⁻ x, err x ∂vectorLaw K (n+1)) ≤ ENNReal.ofReal (C / Y^(1/(4*e):ℝ))

theorem recordTail (hn : 0 < n) (he : 0 < e) : D.RecordTailBound S :=
  ⟨_,tsum_nonneg (D.weightedRecordMass_nonneg S),fun Y hY => D.integral_tail S hn he Y hY⟩

theorem four_record_tails (h : FisherPfaffianDiscriminantInput) :
    quarticDeltaStarData.RecordTailBound S ∧
    ternaryCubicDeltaStarData.RecordTailBound S ∧
    quadricDeltaStarData.RecordTailBound S ∧
    (pfaffianScaledDiscriminantData h).RecordTailBound S :=
  ⟨recordTail _ _ (by decide) (by decide),recordTail _ _ (by decide) (by decide),
   recordTail _ _ (by decide) (by decide),recordTail _ _ (by decide) (by decide)⟩


omit S in
theorem deep_weight_le (v : FinitePrime K) (j : ℕ) (hj : 2 ≤ j) :
    (localVectorHaar v (n+1)).real (D.deepRegion v j) ≤
      representationWeightedMass e (D.recordMass ∅) v j := by
  unfold representationWeightedMass recordMass recordRegion
  rw [ite_eq_left (Or.inr hj)]
  exact le_mul_of_one_le_left (mul_nonneg (by norm_num) measureReal_nonneg)
    (Real.one_le_rpow (primeNorm_one_le v) (by positivity)) |>.trans' (by
      exact le_mul_of_one_le_left measureReal_nonneg (by norm_num))

omit S in
theorem record_ae (hn : 0 < n) (he : 0 < e) :
    ∀ᵐ x ∂vectorLaw K (n+1), (∀ v, D.eval (x v) ≠ 0) ∧
      {v : FinitePrime K | x v ∈ D.deepRegion v 2}.Finite := by
  let := finitePrime_countable (K:=K)
  let A := fun v : FinitePrime K => fun j : ℕ =>
    {x : AdelicVectors K (n+1) | x v ∈ D.deepRegion v j}
  have hm (v : FinitePrime K) (j : ℕ) :
      vectorLaw K (n+1) (A v j) = localVectorHaar v (n+1) (D.deepRegion v j) :=
    (measurePreserving_eval_infinitePi (fun v : FinitePrime K => localVectorHaar v (n+1)) v).measure_preimage
      (D.deepRegion_measurable v j).nullMeasurableSet
  have ha (v : FinitePrime K) : ∀ᵐ x ∂vectorLaw K (n+1), D.eval (x v) ≠ 0 := by
    have hs : Summable (fun j : ℕ => (localVectorHaar v (n+1)).real (D.deepRegion v (j+2))) :=
      Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
        (fun j => D.deep_weight_le v (j+2) (by omega))
        ((summable_nat_add_iff 2).mpr (D.recordLocal ∅ he v))
    have hfin : ∀ᵐ x ∂vectorLaw K (n+1), {j : ℕ | x ∈ A v (j+2)}.Finite := by
      apply ae_finite_setOfPred_mem (s:=fun j => A v (j+2))
      simp_rw [hm]
      have heq := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs
      simp only [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at heq
      rw [←heq]
      exact ENNReal.ofReal_ne_top
    filter_upwards [hfin] with x hx
    intro hz
    apply Set.infinite_univ (α:=ℕ)
    exact hx.subset (by
      intro j _
      change D.eval (x v) ∈ localResidueIdeal v (j+2)
      rw [hz]
      exact Ideal.zero_mem _)
  refine (Filter.Eventually.and (ae_all_iff.mpr ha) ?_)
  apply ae_finite_setOfPred_mem (s:=fun v => A v 2)
  simp_rw [hm]
  have hs : Summable (fun v : FinitePrime K => (localVectorHaar v (n+1)).real (D.deepRegion v 2)) := by
    apply Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) _ (D.recordPrime ∅ hn he)
    intro v
    exact (D.deep_weight_le v 2 le_rfl).trans
      (((summable_nat_add_iff 1).mpr (D.recordLocal ∅ he v)).le_tsum 1
        (fun j _ => representationWeightedMass_nonneg _ _ _ _ (D.recordMass_nonneg _ _ _)))
  have heq := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs
  simp only [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at heq
  rw [←heq]
  exact ENNReal.ofReal_ne_top

end SelmerRank.HomogeneousDiscriminant
