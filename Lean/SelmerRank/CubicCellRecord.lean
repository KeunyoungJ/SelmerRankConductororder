import SelmerRank.CubicFiniteProduct
import SelmerRank.QuarticCellTest
import SelmerRank.QuarticCellArchVolume

/-! A cubic cell uses the full finite labels, including residue data at
ramified primes. The real signs and the half-open radial interval are
tested by the common cut in the archimedean pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField Set MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open HomogeneousDiscriminant CubicFiniteProduct QuarticArchChart
open QuarticPoint (quarticCellLocalEvent_uniform quarticCellCutGraph quarticCellParameter
  quarticCellCutGraph_rational quarticCellArchShell_volume quarticShellSlice)

variable {K : Type} [Field K] [NumberField K]
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hR : LocalRootStability R) (a : IntegralContent K)

/-- The input precision includes the full discriminant order. In particular
this cutoff is independent of the content and of both real cutoffs. -/
def cubicCellPrecision : ℕ :=
  if hi : twistSpecialPrimes H Γ ⊆ i.1.1 then
    max 6 (quarticCellLocalEvent_uniform R H Γ i hR hi).choose else 6

theorem cubicCellPrecision_ge : 6 ≤ cubicCellPrecision R H Γ i hR := by
  unfold cubicCellPrecision
  split
  · exact le_max_left _ _
  · exact le_rfl

def cubicCellLabelAccept (v : FinitePrime K) (c : ℕ) (l : CubicConductorLabel v c) : Prop :=
  ∃ (x : Fin 10 → LocalIntegers v) (p : LocalIntegers v × LocalIntegers v),
    ternaryCubicDeltaStarData.eval x ≠ 0 ∧ cubicConductorPair a v x p ∧
      localNatOrder v (ternaryCubicDeltaStarData.eval x) = l.1 ∧
      localVectorResidue v 10 (c*(1+l.1)) x = l.2 ∧ p ∈ cellLocalEvent R H Γ i.1 i.2.1 v

def cubicCellLabelsAccept (c : ℕ) (l : CubicBodyLabels K c) : Prop :=
  twistSpecialPrimes H Γ ⊆ i.1.1 ∧
    ∀ v : l.1, cubicCellLabelAccept R H Γ i a v.val c (l.2 v)

def cubicCellWeight (c : ℕ) (l : CubicBodyLabels K c) : ℝ :=
  ind (cubicCellLabelsAccept R H Γ i a c l)

theorem cubicCellWeight_abs (c : ℕ) (l : CubicBodyLabels K c) :
    |cubicCellWeight R H Γ i a c l| ≤ 1 := by
  unfold cubicCellWeight ind
  split <;> norm_num

variable (c : ℕ) (hc : cubicCellPrecision R H Γ i hR ≤ c)
include hc in
theorem cubicCellLabelAccept_iff (hi : twistSpecialPrimes H Γ ⊆ i.1.1)
    (v : FinitePrime K) {x : Fin 10 → LocalIntegers v} {p : LocalIntegers v × LocalIntegers v}
    (hx : ternaryCubicDeltaStarData.eval x ≠ 0) (hp : p ∈ localGoodPair v)
    (he : cubicConductorPair a v x p) :
    cubicCellLabelAccept R H Γ i a v c (cubicConductorLabel v c x) ↔
      p ∈ cellLocalEvent R H Γ i.1 i.2.1 v := by
  refine ⟨?_,fun h => ⟨x,p,hx,he,rfl,rfl,h⟩⟩
  rintro ⟨y,q,_,hq,_,hr,h⟩
  have hxy : localVectorCongruent v x y (c*(1+localNatOrder v (ternaryCubicDeltaStarData.eval x))) :=
    fun j => Ideal.Quotient.eq.mp (congrFun hr.symm j)
  have h1 : 1 ≤ c := le_trans (by decide : 1 ≤ 6) ((cubicCellPrecision_ge R H Γ i hR).trans hc)
  have hν := cubicConductorPair_order a v he hx hp
  have hpq : localPairCongruent v c p q := by
    apply cubicConductorPair_congruent a v he hq _ _ _ hxy
    rw [Nat.mul_add c 1,Nat.mul_one]
    apply Nat.add_le_add_left
    exact (show 6 * (localNatOrder v 6 + (contentAt a v).toNat) ≤
      localNatOrder v (ternaryCubicDeltaStarData.eval x) by omega).trans
        (Nat.le_mul_of_pos_left _ h1)
  rw [cubicCellPrecision,dite_eq_left hi] at hc
  exact ((quarticCellLocalEvent_uniform R H Γ i hR hi).choose_spec v p q
    (localPairCongruent_mono ((le_max_right _ _).trans hc) hpq)).mpr h


variable (S : Finset (FinitePrime K)) (hS : i.1.1 ⊆ S)
include hc hS in
theorem cubicCellLabelsAccept_full (y : AdelicVectors K 10) (hy : cubicRecordGood y)
    (p : FiniteLocalSpace K) (hp : ∀ v, p v ∈ localGoodPair v)
    (he : ∀ v, cubicConductorPair a v (y v) (p v)) :
    cubicCellLabelsAccept R H Γ i a c (bodyFullLabel S c y) ↔ p ∈ cellFiniteEvent R H Γ i := by
  let J := S ∪ ternaryCubicDeltaStarData.activePrimes S y
  have hsel (hi : twistSpecialPrimes H Γ ⊆ i.1.1) (v : J) :=
    cubicCellLabelAccept_iff R H Γ i hR a c hc hi v.val (hy.1 v.val) (hp v.val) (he v.val)
  constructor
  · rintro ⟨hi,h⟩ v _
    by_cases hv : v ∈ J
    · exact (hsel hi ⟨v,hv⟩).mp (h ⟨v,hv⟩)
    have hS' : v ∉ S := fun ht => hv (Finset.mem_union_left _ ht)
    have hdisc : localNatOrder v (ternaryCubicDeltaStarData.eval (y v)) < 2 := by
      by_contra! h
      exact hv (Finset.mem_union_right _ ((ternaryCubicDeltaStarData.activePrimes_mem S y hy.2 v).mpr
        ⟨(localResidueIdeal_iff v 2 _).mpr (.inr h),hS'⟩))
    have hν := cubicConductorPair_order a v (he v) (hy.1 v) (hp v)
    rw [cellLocalEvent_outside R H Γ i hi v (fun ht => hS' (hS ht))]
    change localDiscriminant v (p v) ∉ localResidueIdeal v 2
    rw [localResidueIdeal_iff,not_or,not_le]
    exact ⟨localDisc_nonzero v (p v) (hp v).2,by omega⟩
  · intro h
    have hi := cellFiniteEvent_special_subset R H Γ i h
    exact ⟨hi,fun v => (hsel hi v).mpr (h v.val (mem_univ _))⟩

include hc hS in
theorem cubicCellWeight_full (y : AdelicVectors K 10) (hy : cubicRecordGood y)
    (p : FiniteLocalSpace K) (hp : ∀ v, p v ∈ localGoodPair v)
    (he : ∀ v, cubicConductorPair a v (y v) (p v)) :
    cubicCellWeight R H Γ i a c (bodyFullLabel S c y) = ind (p ∈ cellFiniteEvent R H Γ i) := by
  rw [cubicCellWeight,cubicCellLabelsAccept_full R H Γ i hR a c hc S hS y hy p hp he]

include hc hS in
theorem cubicShellCutValue_cell (X : ℝ) (hX : 0 < X)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (q : CubicAdelicClass K) (x : CubicBodyPoint q)
    (hd : ternaryCubicDiscriminant x.val.coordinates ≠ 0)
    (ha : contentIdeal (cubicNormalizedPair x.val hd) = (a.val : NFFractionalIdeal K))
    (hr : regularClass (pairClass (cubicNormalizedPair x.val hd)) = true) :
    let p := cubicNormalizedPair x.val hd
    cubicShellCutValue S c (quarticCellCutGraph H Γ i) (cubicCellWeight R H Γ i a c)
      (fun _ => quarticCellParameter H Γ i a X) (archPairOf p) (cubicBodyVector q x) =
        ind (actualCellInside R H Γ i X (pairClass p)) := by
  intro p
  let r := quarticExactContentLocalPair a p ha
  obtain ⟨j,hj,_⟩ := quarticExactContentLocalPair_index hC a p ha
  have hp := ((quotientIndexEvent_iff hC j r).mp hj).1
  have he := cubicCellWeight_full R H Γ i hR a c hc S hS _ (cubicBodyVector_record q x hInv hd)
    r hp (fun v => cubicConductorPair_rational a v (hInv v) q x hd ha)
  have hcut : (∃ z, quarticCellCutGraph H Γ i ((quarticCellParameter H Γ i a X,archPairOf p),z)) ↔
      quarticCellCutGraph H Γ i ((quarticCellParameter H Γ i a X,archPairOf p),0) := by
    simp only [quarticCellCutGraph,exists_const]
  unfold cubicShellCutValue
  dsimp only
  rw [he,hcut,←quarticCellCutGraph_rational R H Γ i a p ha hr X hX]
  by_cases hg : quarticCellCutGraph H Γ i ((quarticCellParameter H Γ i a X,archPairOf p),0)
  · simp [hg,r]
  · simp [hg,ind]

include hc hS in
theorem cubicShellTestMatches_cell (X Z : ℝ) (hX : 0 < X)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (q : CubicAdelicClass K) :
    cubicShellTestMatches a S c (quarticCellCutGraph H Γ i) (cubicCellWeight R H Γ i a c)
      (fun _ => quarticCellParameter H Γ i a X) q Z (cubicConductorSample a hC X Z)
      (fun p => ind (actualCellInside R H Γ i X (pairClass p))) := by
  intro x hd hp hw _
  have ha : contentIdeal (cubicNormalizedPair x.val hd) = (a.val : NFFractionalIdeal K) := by
    rw [cubicBodyVector_weight hInv hs a q x hd] at hw
    split at hw
    · exact (by assumption : contentIdeal (cubicNormalizedPair x.val hd) = (a.val : NFFractionalIdeal K) ∧
        ∀ w, (cubicAdelicModel x.val w).HasPoint).1
    · contradiction
  let p := cubicNormalizedPair x.val hd
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hv := hp.1.1 v
  simp only [archPairOf,NumberField.mixedEmbedding.normAtPlace_apply] at hv
  have hr := pair_regular p (InfinitePlace.pos_iff.mp hv.1) (InfinitePlace.pos_iff.mp hv.2.1)
  rw [cubicShellCutValue_cell R H Γ i hR a c hc S hS X hX hInv q x hd ha hr,
    cubicBodyGate,dite_eq_left hd]
  by_cases he : actualCellInside R H Γ i X (pairClass p)
  · have ht := he.2.2.2.1
    rw [(cellRadialEndpoints_spec H Γ i).2.2.2] at ht
    have hcut := (div_lt_one hX).mp (ht.2.trans_le (cellRadialEndpoints_spec H Γ i).2.2.1)
    rw [ite_eq_left ((cubicConductorSample_mem a hC X Z p).mpr ⟨ha,hp,hcut⟩)]
  · simp [ind,show ¬ actualCellInside R H Γ i X (pairClass (cubicNormalizedPair x.val hd)) from he]

variable (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (hM : MattuckInput K)

include hc hS hInv hs hM in
theorem cubicCellWeight_integral :
    (∫ y, bodyFiniteFull a S c (cubicCellWeight R H Γ i a c) y ∂vectorLaw K 10) =
      (∏' v : FinitePrime K, CubicLocalCalibration.factor v) * ((excessNorm a)^10)⁻¹ *
        (rawPairHaarLaw K).real (cellFiniteEvent R H Γ i) := by
  let := finitePrime_countable (K:=K)
  let A := cellFiniteEvent R H Γ i
  let G := Set.univ.pi (fun v : FinitePrime K => localGoodPair v)
  let f := A.indicator (fun _ => (1:ℝ))
  have hA : MeasurableSet A := MeasurableSet.univ_pi (cellLocalEvent_measurable R H hR Γ i.1 i.2.1)
  have hm : Measurable f := measurable_const.indicator hA
  have hsub : A ⊆ G := fun p hp v hv => (hp v hv).1
  have hi : (∫ p in G, f p ∂rawPairHaarLaw K) = (rawPairHaarLaw K).real A := by
    unfold f
    rw [integral_indicator hA,
      Measure.restrict_restrict hA,Set.inter_eq_left.mpr hsub,setIntegral_const,smul_eq_mul,mul_one]
  have hpatch := fun v => CubicLocalCellMass.patches v (hInv v) hM a
  rw [←hi,←integral_raw hInv hs a hpatch f hm]
  apply integral_congr_ae
  filter_upwards [ternaryCubicDeltaStarData.record_ae (K:=K) (by decide) (by decide)] with y hy
  rw [bodyFiniteFull]
  by_cases hw : cubicFullVectorWeight a y = 0
  · simp [hw]
  obtain ⟨hp,he,_⟩ := rawMap_spec hInv hs a y hy hw
  rw [cubicCellWeight_full R H Γ i hR a c hc S hS y hy _ hp he]
  simp only [ind,f,A,Set.indicator_apply]

theorem cubicShellMain_constant {P D : Type}
    (Ω : (P × ArchPair K) × D → Prop)
    (u : CubicBodyLabels K c → ℝ) (t : P) (Z d : ℝ) (hZ : 0 < Z) :
    cubicShellMain a S c Ω u (fun _ => t) d Z =
      (3:ℝ)⁻¹^Module.finrank ℚ K * (cubicArchScale K d *
        (volume.real (shellBase Ω a Z t) * ∫ y, bodyFiniteFull a S c u y ∂vectorLaw K 10)) := by
  rw [cubicShellMain,cubicShellHaarMain,mul_assoc (cubicArchScale K d)]
  congr 2
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  simp only [bodyFiniteFull,cubicShellLabelWeight]
  field_simp [(QuarticPoint.bodyShellBound_pos a Z hZ).ne']

include hc hS hInv hs hM in
/-- The content dilation in the radial shell cancels the content
factor of the finite pair measure. -/
theorem cubicShellMain_cell (X Z d : ℝ) (hX : 0 < X) (hZ : 0 < Z) :
    cubicShellMain a S c (quarticCellCutGraph H Γ i) (cubicCellWeight R H Γ i a c)
      (fun _ => quarticCellParameter H Γ i a X) d Z =
      pairScale K d * (cellPairVolume R H Γ i X (2*Z) - cellPairVolume R H Γ i X Z) := by
  rw [cubicShellMain_constant a c S _ _ _ Z d hZ,
    cubicCellWeight_integral R H Γ i hR a c hc S hS hInv hs hM,
    quarticCellParameter,quarticCellArchShell_volume H Γ i a X Z hX hZ,
    cellPairVolume_product_measure R H hR Γ i X (2*Z) hX (by positivity),
    cellPairVolume_product_measure R H hR Γ i X Z hX hZ,←scale_eq]
  simp only [Measure.real_def,Measure.prod_prod,ENNReal.toReal_mul]
  have hn := (zero_lt_one.trans_le (excessNorm_one_le a)).ne'
  have hb := (baseCovolume_pos (K:=K)).ne'
  field_simp

end SelmerRank.CubicPoint
