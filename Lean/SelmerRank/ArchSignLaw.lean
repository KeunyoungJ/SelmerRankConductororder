import SelmerRank.ArchConductorVolume
import SelmerRank.ArchHilbert
import SelmerRank.PairLocalData
import SelmerRank.LocalRootTests

set_option autoImplicit false
noncomputable section
open NumberField InfinitePlace NumberField.mixedEmbedding MeasureTheory Set
open scoped NumberField Classical ENNReal Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def archSigns (p : ArchPair K) : RealPlaces K → Bool :=
  fun v => decide ((archDiscriminant p).1 v < 0)

theorem archSigns_measurable (s : RealPlaces K → Bool) :
    MeasurableSet {p : ArchPair K | archSigns p = s} := by
  have he : {p : ArchPair K | archSigns p = s} =
      ⋂ v : RealPlaces K, {p | archSigns p v = s v} := by ext p; simp [funext_iff]
  rw [he]
  apply MeasurableSet.iInter
  intro v
  cases h : s v
  · have he : {p : ArchPair K | archSigns p v = false} = {p | 0 ≤ (archDiscriminant p).1 v} := by
      ext p
      simp [archSigns]
    rw [he]
    exact measurableSet_le measurable_const ((continuous_apply v).comp (continuous_fst.comp archDiscriminant_continuous)).measurable
  · have he : {p : ArchPair K | archSigns p v = true} = {p | (archDiscriminant p).1 v < 0} := by
      ext p
      simp [archSigns]
    rw [he]
    exact measurableSet_lt ((continuous_apply v).comp (continuous_fst.comp archDiscriminant_continuous)).measurable measurable_const

theorem archSigns_radial (p : ArchPair K) (t : ℝ) (ht : 0 < t) :
    archSigns (radialDilation t p) = archSigns p := by
  funext v
  unfold archSigns
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have h := radialDilation_discriminant t ht p
  rw [h]
  change t^(1/(Module.finrank ℚ K:ℝ))*(archDiscriminant p).1 v < 0 ↔ _
  simpa only [mul_zero] using (show t^(1/(Module.finrank ℚ K:ℝ))*(archDiscriminant p).1 v <
      t^(1/(Module.finrank ℚ K:ℝ))*0 ↔ (archDiscriminant p).1 v < 0 from
    mul_lt_mul_iff_of_pos_left (Real.rpow_pos_of_pos ht _))

theorem archSigns_shape (p : ArchPair K) (hp : archRegular p) :
    archSigns (archShape p) = archSigns p :=
  archSigns_radial p _ (inv_pos.mpr (archPairHeight_pos p hp))

theorem archSigns_pair (p : Pair K) (v : RealPlaces K) :
    archSigns (archPairOf p) v = decide (v.val.embedding_of_isReal v.property (shortCurve p).Δ < 0) := by
  unfold archSigns
  rw [archDiscriminant_pair]
  rfl

theorem archSigns_class_invariant (p q : Pair K) (h : pairClass p = pairClass q) :
    archSigns (archPairOf p) = archSigns (archPairOf q) := by
  obtain ⟨u,hu⟩ := scale_eq_twistPair (Quotient.exact h)
  funext v
  rw [archSigns_pair,archSigns_pair,hu]
  have hh := shortDisc_twist (u^2) p
  have he : (shortCurve (twistPair (u^2) p)).Δ = (shortCurve p).Δ*((u:K)^12) := by
    have hh' := congrArg (fun d : Kˣ => (d:K)) hh
    change (shortCurve (twistPair (u^2) p)).Δ = (shortCurve p).Δ*((((u^2)^6:Kˣ):K)) at hh'
    simpa only [Units.val_pow_eq_pow_val,← pow_mul] using hh'
  rw [he,map_mul,map_pow]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have hnonzero : v.val.embedding_of_isReal v.property (u:K) ≠ 0 :=
    (map_ne_zero_iff _ (v.val.embedding_of_isReal v.property).injective).mpr u.ne_zero
  have hpos : 0 < (v.val.embedding_of_isReal v.property (u:K))^12 :=
    (show Even (12:ℕ) by decide).pow_pos hnonzero
  simpa only [zero_mul] using (show v.val.embedding_of_isReal v.property (shortCurve p).Δ *
      (v.val.embedding_of_isReal v.property (u:K))^12 < 0*(v.val.embedding_of_isReal v.property (u:K))^12 ↔
      v.val.embedding_of_isReal v.property (shortCurve p).Δ < 0 from mul_lt_mul_iff_of_pos_right hpos).symm

def classArchSigns (E : IsoClass K) : RealPlaces K → Bool := archSigns (archPairOf E.out)

theorem classArchSigns_eq (p : Pair K) :
    classArchSigns (pairClass p) = archSigns (archPairOf p) :=
  archSigns_class_invariant _ _ (Quotient.out_eq (pairClass p))

def archSignBit (d : Kˣ) (s : RealPlaces K → Bool) : ZMod 2 :=
  ∑ v : RealPlaces K, if v.val.embedding_of_isReal v.property (d:K) < 0 ∧ s v = true then 1 else 0

theorem archSignBit_class (d : Kˣ) (E : IsoClass K) :
    archSignBit d (classArchSigns E) =
      ∑ v : InfinitePlace K, archHilbertBit v d (shortCurve E.out).Δ' := by
  unfold archSignBit classArchSigns
  have he (v : RealPlaces K) : (if v.val.embedding_of_isReal v.property (d:K) < 0 ∧
      archSigns (archPairOf E.out) v = true then (1:ZMod 2) else 0) =
      archHilbertBit v.val d (shortCurve E.out).Δ' := by
    simp only [archSigns_pair,decide_eq_true_eq,archHilbertBit_real v.val v.property]
    rfl
  simp_rw [he]
  have h := Fintype.sum_subtype_add_sum_subtype (fun v : InfinitePlace K => v.IsReal)
    (fun v => archHilbertBit v d (shortCurve E.out).Δ')
  have hz : (∑ v : {v : InfinitePlace K // ¬v.IsReal}, archHilbertBit v.val d (shortCurve E.out).Δ') = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    exact archHilbertBit_complex v.val (not_isReal_iff_isComplex.mp v.property) d _
  rw [hz,add_zero] at h
  exact h

def weightedShapeLaw (K : Type) [Field K] [NumberField K] : Measure (ArchPair K) :=
  (archMoment K (5/6))⁻¹ • (shapeMeasure K).withDensity
    (fun p => ENNReal.ofReal ((archRatio p)^(-(5/6:ℝ))))

theorem weightedShapeLaw_probability : IsProbabilityMeasure (weightedShapeLaw K) := by
  constructor
  rw [weightedShapeLaw,Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,← archMoment,ENNReal.inv_mul_cancel]
  · exact (archMoment_positive (K := K) _).ne'
  · exact (archMoment_finite (K := K) (by norm_num : (0:ℝ)<5/6) (by norm_num)).ne

theorem weightedShapeLaw_ae_regular : ∀ᵐ p ∂weightedShapeLaw K, archRegular p := by
  exact (shapeMeasure_ae_regular (K := K)).filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr
    ((Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)))

end SelmerRank
