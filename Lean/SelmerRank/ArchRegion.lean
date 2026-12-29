import SelmerRank.UnitRegion
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option autoImplicit false
noncomputable section
open NumberField InfinitePlace NumberField.mixedEmbedding MeasureTheory
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

abbrev ArchPair (K : Type) [Field K] [NumberField K] := mixedSpace K × mixedSpace K

def archPairOf (p : Pair K) : ArchPair K :=
  (mixedEmbedding K p.val.1, mixedEmbedding K p.val.2)

def archDiscriminant (p : ArchPair K) : mixedSpace K :=
  -16*(4*p.1^3+27*p.2^2)

def placeHeight (p : ArchPair K) (v : InfinitePlace K) : ℝ :=
  max (normAtPlace v p.1 ^ 3) (normAtPlace v p.2 ^ 2)

def archPairHeight (p : ArchPair K) : ℝ :=
  ∏ v : InfinitePlace K, placeHeight p v ^ v.mult

def archRatio (p : ArchPair K) : ℝ :=
  ∏ v : InfinitePlace K, (normAtPlace v (archDiscriminant p) / placeHeight p v)^v.mult

def archRegular (p : ArchPair K) : Prop :=
  ∀ v : InfinitePlace K, 0 < normAtPlace v p.1 ∧ 0 < normAtPlace v p.2 ∧
    0 < normAtPlace v (archDiscriminant p)

theorem placeHeight_nonneg (p : ArchPair K) (v : InfinitePlace K) : 0 ≤ placeHeight p v :=
  (pow_nonneg (normAtPlace_nonneg v p.1) _).trans (le_max_left _ _)

theorem placeHeight_pos (p : ArchPair K) (hp : archRegular p) (v : InfinitePlace K) :
    0 < placeHeight p v := (pow_pos (hp v).1 _).trans_le (le_max_left _ _)

theorem archPairHeight_nonneg (p : ArchPair K) : 0 ≤ archPairHeight p :=
  Finset.prod_nonneg fun v _ => pow_nonneg (placeHeight_nonneg p v) _

theorem archPairHeight_pos (p : ArchPair K) (hp : archRegular p) : 0 < archPairHeight p :=
  Finset.prod_pos fun v _ => pow_pos (placeHeight_pos p hp v) _

theorem archRatio_pos (p : ArchPair K) (hp : archRegular p) : 0 < archRatio p :=
  Finset.prod_pos fun v _ => pow_pos (div_pos (hp v).2.2 (placeHeight_pos p hp v)) _

theorem archDiscriminant_pair (p : Pair K) :
    archDiscriminant (archPairOf p) = mixedEmbedding K (shortCurve p).Δ := by
  rw [shortCurve_discriminant]
  simp only [archDiscriminant,archPairOf,map_mul,map_neg,map_add,map_pow]
  simp only [map_ofNat]

theorem placeHeight_pair (p : Pair K) (v : InfinitePlace K) :
    placeHeight (archPairOf p) v = archLocalHeight p v := by
  simp [placeHeight,archPairOf,archLocalHeight,normAtPlace_apply]

theorem archPairHeight_pair (p : Pair K) : archPairHeight (archPairOf p) = archHeight p := by
  unfold archPairHeight archHeight
  simp only [placeHeight_pair,archLocalHeight]

theorem archRatio_pair (p : Pair K) : archRatio (archPairOf p) = archDiscriminantRatio p := by
  unfold archRatio archDiscriminantRatio
  simp only [archDiscriminant_pair,normAtPlace_apply,placeHeight_pair,archLocalHeight]

theorem archRegular_pair (p : Pair K) (ha : p.val.1 ≠ 0) (hb : p.val.2 ≠ 0) :
    archRegular (archPairOf p) := by
  intro v
  rw [archDiscriminant_pair]
  simp only [archPairOf,normAtPlace_apply]
  exact ⟨InfinitePlace.pos_iff.mpr ha, InfinitePlace.pos_iff.mpr hb,
    InfinitePlace.pos_iff.mpr (shortCurve p).Δ'.ne_zero⟩

def archCenter (p : ArchPair K) : NumberField.Units.dirichletUnitTheorem.logSpace K :=
  fun v => (v.val.mult:ℝ)*(Real.log (placeHeight p v.val)-
    Real.log (archPairHeight p)/(Module.finrank ℚ K:ℝ))/12

def archUnitRegion (p : ArchPair K) : Prop :=
  archCenter p ∈ ZSpan.fundamentalDomain (unitRegionBasis K)

theorem archUnitRegion_pair (p : Pair K) : archUnitRegion (archPairOf p) ↔ inUnitRegion p := by
  unfold archUnitRegion inUnitRegion
  have h : archCenter (archPairOf p) = unitLogCoordinate p := by
    funext v
    simp [archCenter,unitLogCoordinate,meanLogHeight,placeHeight_pair,archPairHeight_pair]
  rw [h]

def radialDilation (t : ℝ) (p : ArchPair K) : ArchPair K :=
  (t^(1/(3*(Module.finrank ℚ K:ℝ))) • p.1,
    t^(1/(2*(Module.finrank ℚ K:ℝ))) • p.2)

theorem radialDilation_placeHeight (t : ℝ) (ht : 0 < t) (p : ArchPair K) (v : InfinitePlace K) :
    placeHeight (radialDilation t p) v =
      t^(1/(Module.finrank ℚ K:ℝ))*placeHeight p v := by
  have hn : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  unfold placeHeight radialDilation
  rw [normAtPlace_smul,normAtPlace_smul,abs_of_nonneg (Real.rpow_nonneg ht.le _),
    abs_of_nonneg (Real.rpow_nonneg ht.le _),mul_pow,mul_pow,← Real.rpow_mul_natCast ht.le,
    ← Real.rpow_mul_natCast ht.le]
  have h3 : 1/(3*(Module.finrank ℚ K:ℝ))*3 = 1/(Module.finrank ℚ K:ℝ) := by field_simp
  have h2 : 1/(2*(Module.finrank ℚ K:ℝ))*2 = 1/(Module.finrank ℚ K:ℝ) := by field_simp
  push_cast
  rw [h3,h2,← mul_max_of_nonneg _ _ (Real.rpow_nonneg ht.le _)]

theorem radialDilation_height (t : ℝ) (ht : 0 < t) (p : ArchPair K) :
    archPairHeight (radialDilation t p) = t * archPairHeight p := by
  unfold archPairHeight
  simp_rw [radialDilation_placeHeight _ ht,mul_pow,Finset.prod_mul_distrib,
    ← Real.rpow_mul_natCast ht.le]
  rw [← Real.rpow_sum_of_pos ht,← Finset.mul_sum,← Nat.cast_sum,sum_mult_eq]
  have hn : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  rw [one_div_mul_cancel hn,Real.rpow_one]

theorem radialDilation_discriminant (t : ℝ) (ht : 0 < t) (p : ArchPair K) :
    archDiscriminant (radialDilation t p) =
      t^(1/(Module.finrank ℚ K:ℝ)) • archDiscriminant p := by
  have hn : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have h3 : (t^(1/(3*(Module.finrank ℚ K:ℝ))))^3 = t^(1/(Module.finrank ℚ K:ℝ)) := by
    rw [← Real.rpow_mul_natCast ht.le]
    congr 1
    push_cast
    field_simp
  have h2 : (t^(1/(2*(Module.finrank ℚ K:ℝ))))^2 = t^(1/(Module.finrank ℚ K:ℝ)) := by
    rw [← Real.rpow_mul_natCast ht.le]
    congr 1
    push_cast
    field_simp
  unfold archDiscriminant radialDilation
  rw [smul_pow,smul_pow,h3,h2, mul_smul_comm,mul_smul_comm,← smul_add,mul_smul_comm]

theorem radialDilation_regular (t : ℝ) (ht : 0 < t) (p : ArchPair K) :
    archRegular (radialDilation t p) ↔ archRegular p := by
  unfold archRegular
  simp_rw [radialDilation_discriminant _ ht]
  simp only [radialDilation,normAtPlace_smul,
    abs_of_nonneg (Real.rpow_nonneg ht.le _),mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos ht _)]

theorem radialDilation_ratio (t : ℝ) (ht : 0 < t) (p : ArchPair K) :
    archRatio (radialDilation t p) = archRatio p := by
  unfold archRatio
  simp_rw [radialDilation_discriminant _ ht,normAtPlace_smul,
    abs_of_nonneg (Real.rpow_nonneg ht.le _),radialDilation_placeHeight _ ht,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht _).ne']

theorem radialDilation_center (t : ℝ) (ht : 0 < t) (p : ArchPair K) (hp : archRegular p) :
    archCenter (radialDilation t p) = archCenter p := by
  funext v
  simp only [archCenter,radialDilation_placeHeight _ ht,radialDilation_height _ ht]
  rw [Real.log_mul (Real.rpow_pos_of_pos ht _).ne' (placeHeight_pos p hp _).ne',
    Real.log_rpow ht,Real.log_mul ht.ne' (archPairHeight_pos p hp).ne']
  ring

theorem radialDilation_unitRegion (t : ℝ) (ht : 0 < t) (p : ArchPair K) (hp : archRegular p) :
    archUnitRegion (radialDilation t p) ↔ archUnitRegion p := by
  rw [archUnitRegion,archUnitRegion,radialDilation_center t ht p hp]

end SelmerRank
