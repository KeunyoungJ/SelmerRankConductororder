import SelmerRank.ArchRegion
import SelmerRank.ConductorLimitLaw

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set
open scoped NumberField Classical ENNReal Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem placeHeight_continuous (v : InfinitePlace K) :
    Continuous (fun p : ArchPair K => placeHeight p v) := by
  unfold placeHeight
  exact ((continuous_normAtPlace v).comp continuous_fst).pow 3 |>.max
    (((continuous_normAtPlace v).comp continuous_snd).pow 2)

theorem archPairHeight_continuous : Continuous (archPairHeight : ArchPair K → ℝ) := by
  unfold archPairHeight
  exact continuous_finsetProd _ (fun v _ => (placeHeight_continuous v).pow _)

theorem archDiscriminant_continuous : Continuous (archDiscriminant : ArchPair K → mixedSpace K) := by
  unfold archDiscriminant
  fun_prop

theorem archRatio_measurable : Measurable (archRatio : ArchPair K → ℝ) := by
  unfold archRatio
  exact Finset.measurable_prod _ fun v _ =>
    (((continuous_normAtPlace v).comp archDiscriminant_continuous).measurable.div
      (placeHeight_continuous v).measurable).pow_const _

theorem archRegular_measurable : MeasurableSet {p : ArchPair K | archRegular p} := by
  unfold archRegular
  rw [show {p : ArchPair K | ∀ v : InfinitePlace K, 0 < normAtPlace v p.1 ∧ 0 < normAtPlace v p.2 ∧ 0 < normAtPlace v (archDiscriminant p)} = (⋂ v : InfinitePlace K, {p : ArchPair K | 0 < normAtPlace v p.1 ∧ 0 < normAtPlace v p.2 ∧ 0 < normAtPlace v (archDiscriminant p)}) by ext p; simp]
  apply MeasurableSet.iInter
  intro v
  exact (measurableSet_lt measurable_const ((continuous_normAtPlace v).comp continuous_fst).measurable).inter
    ((measurableSet_lt measurable_const ((continuous_normAtPlace v).comp continuous_snd).measurable).inter
      (measurableSet_lt measurable_const ((continuous_normAtPlace v).comp archDiscriminant_continuous).measurable))

theorem archCenter_measurable : Measurable (archCenter : ArchPair K →
    NumberField.Units.dirichletUnitTheorem.logSpace K) := by
  apply measurable_pi_iff.mpr
  intro v
  unfold archCenter
  exact (measurable_const.mul (((placeHeight_continuous v.val).measurable.log).sub
    (archPairHeight_continuous.measurable.log.div_const _))).div_const _

theorem archUnitRegion_measurable : MeasurableSet {p : ArchPair K | archUnitRegion p} :=
  (ZSpan.fundamentalDomain_measurableSet (unitRegionBasis K)).preimage archCenter_measurable

def archDomain (p : ArchPair K) : Prop := archRegular p ∧ archUnitRegion p

theorem archDomain_measurable : MeasurableSet {p : ArchPair K | archDomain p} :=
  archRegular_measurable.inter archUnitRegion_measurable

theorem radialDilation_domain (t : ℝ) (ht : 0 < t) (p : ArchPair K) :
    archDomain (radialDilation t p) ↔ archDomain p := by
  unfold archDomain
  rw [radialDilation_regular t ht p]
  constructor
  · rintro ⟨hp,hr⟩
    exact ⟨hp,(radialDilation_unitRegion t ht p hp).mp hr⟩
  · rintro ⟨hp,hr⟩
    exact ⟨hp,(radialDilation_unitRegion t ht p hp).mpr hr⟩

theorem radialDilation_mul (t u : ℝ) (ht : 0 < t) (hu : 0 < u) (p : ArchPair K) :
    radialDilation t (radialDilation u p) = radialDilation (t*u) p := by
  unfold radialDilation
  simp only [smul_smul,Real.mul_rpow ht.le hu.le]

def archShape (p : ArchPair K) : ArchPair K :=
  radialDilation (archPairHeight p)⁻¹ p

theorem archShape_height (p : ArchPair K) (hp : archRegular p) :
    archPairHeight (archShape p) = 1 := by
  unfold archShape
  rw [radialDilation_height _ (inv_pos.mpr (archPairHeight_pos p hp)),inv_mul_cancel₀ (archPairHeight_pos p hp).ne']

theorem archShape_invariant (t : ℝ) (ht : 0 < t) (p : ArchPair K) (hp : archRegular p) :
    archShape (radialDilation t p) = archShape p := by
  unfold archShape
  rw [radialDilation_height t ht,radialDilation_mul _ _ (inv_pos.mpr
    (mul_pos ht (archPairHeight_pos p hp))) ht,mul_inv,mul_right_comm,inv_mul_cancel₀ ht.ne',one_mul]

theorem archShape_measurable : Measurable (archShape : ArchPair K → ArchPair K) := by
  unfold archShape radialDilation
  have hh := (archPairHeight_continuous (K := K)).measurable.inv
  exact (hh.pow_const _ |>.smul measurable_fst).prodMk (hh.pow_const _ |>.smul measurable_snd)

theorem radialDilation_measurable (t : ℝ) : Measurable (radialDilation t : ArchPair K → ArchPair K) := by
  unfold radialDilation
  fun_prop

theorem radialDilation_volume (t : ℝ) (ht : 0 < t) :
    Measure.map (radialDilation t : ArchPair K → ArchPair K) volume =
      ENNReal.ofReal (t^(-(5/6:ℝ))) • volume := by
  let n := Module.finrank ℚ K
  let r := t^(1/(3*(n:ℝ)))
  let u := t^(1/(2*(n:ℝ)))
  have hn : (n:ℝ) ≠ 0 := by dsimp [n]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have hu : 0 < u := Real.rpow_pos_of_pos ht _
  change Measure.map (Prod.map (r • ·) (u • ·)) ((volume : Measure (mixedSpace K)).prod volume) =
    ENNReal.ofReal (t^(-(5/6:ℝ))) • ((volume : Measure (mixedSpace K)).prod volume)
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_addHaar_smul _ hr.ne',Measure.map_addHaar_smul _ hu.ne',
    mixedEmbedding.finrank,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)),
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hu.le _)),Measure.prod_smul_left,
    Measure.prod_smul_right,smul_smul,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp [r,u,n]
  rw [← Real.rpow_mul_natCast ht.le,← Real.rpow_mul_natCast ht.le,← Real.rpow_neg ht.le,
    ← Real.rpow_neg ht.le,← Real.rpow_add ht]
  congr 1
  dsimp [n] at hn
  field_simp
  ring

/-- The shape measure is obtained by restricting the volume to the
normalized unit region of height less than one. -/
def archShell (Z : ℝ) (U : Set (ArchPair K)) : Set (ArchPair K) :=
  {p | archDomain p ∧ archPairHeight p < Z ∧ archShape p ∈ U}

theorem archShell_measurable (Z : ℝ) {U : Set (ArchPair K)} (hU : MeasurableSet U) :
    MeasurableSet (archShell Z U) :=
  archDomain_measurable.inter ((measurableSet_lt archPairHeight_continuous.measurable measurable_const).inter
    (hU.preimage archShape_measurable))

def shapeMeasure (K : Type) [Field K] [NumberField K] : Measure (ArchPair K) :=
  Measure.map archShape (volume.restrict (archShell 1 Set.univ))

theorem shapeMeasure_apply {U : Set (ArchPair K)} (hU : MeasurableSet U) :
    shapeMeasure K U = volume (archShell 1 U) := by
  rw [shapeMeasure,Measure.map_apply archShape_measurable hU,
    Measure.restrict_apply (hU.preimage archShape_measurable)]
  congr 1
  ext p
  simp [archShell,and_assoc,and_comm]

theorem archShell_preimage (t : ℝ) (ht : 0 < t) (U : Set (ArchPair K)) :
    radialDilation t ⁻¹' archShell t U = archShell 1 U := by
  ext p
  simp only [mem_preimage,archShell,mem_ofPred_eq,radialDilation_domain t ht p]
  constructor
  · rintro ⟨hp,hH,hU⟩
    rw [radialDilation_height _ ht] at hH
    rw [archShape_invariant _ ht _ hp.1] at hU
    exact ⟨hp,lt_of_mul_lt_mul_left (by simpa using hH) ht.le,hU⟩
  · rintro ⟨hp,hH,hU⟩
    rw [radialDilation_height _ ht,archShape_invariant _ ht _ hp.1]
    exact ⟨hp,by simpa using mul_lt_mul_of_pos_left hH ht,hU⟩

theorem archShell_volume (Z : ℝ) (hZ : 0 < Z) {U : Set (ArchPair K)} (hU : MeasurableSet U) :
    volume (archShell Z U) = ENNReal.ofReal (Z^(5/6:ℝ))*shapeMeasure K U := by
  have hmap := radialDilation_volume (K := K) Z⁻¹ (inv_pos.mpr hZ)
  have he : radialDilation Z⁻¹ ⁻¹' archShell 1 U = archShell Z U := by
    ext p
    simp only [mem_preimage,archShell,mem_ofPred_eq,radialDilation_domain _ (inv_pos.mpr hZ) p]
    constructor
    · rintro ⟨hp,hH,hU'⟩
      rw [radialDilation_height _ (inv_pos.mpr hZ)] at hH
      rw [archShape_invariant _ (inv_pos.mpr hZ) _ hp.1] at hU'
      exact ⟨hp,by rwa [← div_eq_inv_mul,div_lt_one hZ] at hH,hU'⟩
    · rintro ⟨hp,hH,hU'⟩
      rw [radialDilation_height _ (inv_pos.mpr hZ),archShape_invariant _ (inv_pos.mpr hZ) _ hp.1]
      exact ⟨hp,by rwa [← div_eq_inv_mul,div_lt_one hZ],hU'⟩
  rw [shapeMeasure_apply hU,← he,← Measure.map_apply (radialDilation_measurable _) (archShell_measurable _ hU),
    hmap,Measure.smul_apply,Real.inv_rpow hZ.le,← Real.rpow_neg hZ.le,neg_neg,smul_eq_mul]

end SelmerRank
