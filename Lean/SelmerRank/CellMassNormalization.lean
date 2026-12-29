import SelmerRank.RawCellData
import SelmerRank.FixedCylinderLimit
import SelmerRank.RadialInterval
import SelmerRank.UnweightedCentralCount

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set Filter
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem probabilityProduct_hasProd_real {ι : Type} (f : ι → ℝ≥0∞) (h : ∀ v, f v ≤ 1) :
    HasProd (fun v => (f v).toReal) (∏' v, f v).toReal := by
  have htop : (∏' v,f v) ≠ ∞ := by
    rw [ENNReal.tprod_eq_iInf_prod h]
    exact ((iInf_le _ ∅).trans_lt (by simp)).ne
  have hh := (ENNReal.multipliable_of_le_one h).hasProd
  have hlim := (ENNReal.continuousAt_toReal htop).tendsto.comp hh
  change Tendsto (fun S : Finset ι => (∏ v ∈ S, f v).toReal) atTop _ at hlim
  change Tendsto (fun S : Finset ι => ∏ v ∈ S, (f v).toReal) atTop _
  simpa only [ENNReal.toReal_prod] using hlim

theorem weightedProbability_stratum_real (hC : LocalConductorInput K) (hSt : LocalConductorStability hC)
    (v : FinitePrime K) (j : ℕ) (A : Set (LocalIntegers v × LocalIntegers v)) (hA : MeasurableSet A)
    (h : A ⊆ localQuotientStratum hC v j) :
    weightedLocalFactor hC (5/6) v*(localWeightedProbability hC (5/6) v).real A =
      primeNorm v^((5/6:ℝ)*(j:ℝ))*(localPairHaar v).real A := by
  have hm : weightedLocalMeasure hC (5/6) v A =
      ENNReal.ofReal (primeNorm v^((5/6:ℝ)*(j:ℝ)))*localPairHaar v A := by
    rw [weightedLocalMeasure_apply hC hSt _ v A hA,tsum_eq_single j,inter_eq_right.mpr h]
    intro k hk
    have he : localQuotientStratum hC v k ∩ A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hk (hp.1.2.2.symm.trans (h hp.2).2.2)
    rw [he,measure_empty,mul_zero]
  have hpos := weightedLocalFactor_pos hC hSt (s:=5/6) (by norm_num) (by norm_num) v
  rw [Measure.real_def,localWeightedProbability,Measure.smul_apply,smul_eq_mul,hm,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_mul,ENNReal.toReal_ofReal hpos.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (primeNorm_pos v).le _),Measure.real_def]
  field_simp

def cellUnweightedMass {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) : ℝ :=
  (∏' v : FinitePrime K, localPairHaar v (cellLocalEvent R H Γ i.1 i.2.1 v)).toReal

theorem cellUnweightedMass_nonneg {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) :
    0 ≤ cellUnweightedMass R H Γ i := ENNReal.toReal_nonneg

theorem cellUnweightedMass_le_fixed {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (S : Finset (FinitePrime K)) (hI : i.1.1 ⊆ S) (hS : twistSpecialPrimes H Γ ⊆ i.1.1) :
    cellUnweightedMass R H Γ i ≤ fixedCylinderMass hC (cellCylinder R H hR Γ i S) := by
  let f : FinitePrime K → ℝ≥0∞ := fun v => localPairHaar v (cellLocalEvent R H Γ i.1 i.2.1 v)
  let g : FinitePrime K → ℝ≥0∞ := fun v => if v ∈ S then f v else
    localPairHaar v (localQuotientStratum hC v 0)
  have hf : ∀ v, f v ≤ 1 := fun _ => MeasureTheory.prob_le_one
  have hg : ∀ v, g v ≤ 1 := by intro v; by_cases hv : v ∈ S <;> simp [g,hv,hf,MeasureTheory.prob_le_one]
  have hle (v : FinitePrime K) : f v ≤ g v := by
    by_cases hv : v ∈ S
    · simp [g,hv]
    · rw [show g v = localPairHaar v (localQuotientStratum hC v 0) by simp [g,hv]]
      apply measure_mono
      intro p hp
      have hh := cellLocalEvent_quotient R H Γ i.1 i.2.1 v p hp hS
      rwa [recordQuotient,dite_eq_right (fun h => hv (hI h))] at hh
  let a : FinitePrime K → ℝ≥0∞ := fun v => if v ∈ S then f v else 1
  let b : FinitePrime K → ℝ≥0∞ := fun v => if v ∈ S then 1 else localPairHaar v (localQuotientStratum hC v 0)
  have ha : ∀ v, a v ≤ 1 := by intro v; by_cases hv : v ∈ S <;> simp [a,hv,hf]
  have hb : ∀ v, b v ≤ 1 := by intro v; by_cases hv : v ∈ S <;> simp [b,hv,MeasureTheory.prob_le_one]
  have hprod := (probabilityProduct_hasProd_real a ha).mul (probabilityProduct_hasProd_real b hb)
  have he : (fun v => (a v).toReal*(b v).toReal) = fun v => (g v).toReal := by
    funext v
    by_cases hv : v ∈ S <;> simp [a,b,g,hv]
  rw [he] at hprod
  have hgprod := (probabilityProduct_hasProd_real g hg).unique hprod
  have ha' : (∏' v,a v).toReal = cylinderMass (cellCylinder R H hR Γ i S) := by
    have hh : HasProd (fun v => (a v).toReal) (∏ v ∈ S, (f v).toReal) := by
      have h := hasProd_prod_of_ne_finset_one (L:=SummationFilter.unconditional _) (s:=S) (f:=fun v => (a v).toReal) (by intro v hv; simp [a,hv])
      convert h using 1
      apply Finset.prod_congr rfl
      intro v hv
      simp [a,hv]
    rw [(probabilityProduct_hasProd_real a ha).unique hh]
    unfold cylinderMass
    change ∏ v ∈ S, (f v).toReal = ∏ v ∈ S.attach, (f v.val).toReal
    rw [Finset.prod_attach S (fun v => (f v).toReal)]
  have hb' : (∏' v,b v).toReal = ∏' v : FinitePrime K, if v ∈ S then 1 else localDensity hC v 0 := by
    rw [← (probabilityProduct_hasProd_real b hb).tprod_eq]
    apply tprod_congr
    intro v
    by_cases hv : v ∈ S <;> simp [b,hv,localDensity,Measure.real_def]
  have hleprod : (∏' v,f v) ≤ ∏' v,g v := by
    rw [ENNReal.tprod_eq_iInf_prod hf,ENNReal.tprod_eq_iInf_prod hg]
    apply le_iInf
    intro T
    exact (iInf_le _ T).trans (Finset.prod_le_prod fun v _ => hle v)
  have hgfin : (∏' v,g v) ≠ ∞ := by
    rw [ENNReal.tprod_eq_iInf_prod hg]
    exact ((iInf_le _ ∅).trans_lt (by simp)).ne
  have hh := ENNReal.toReal_mono hgfin hleprod
  rw [hgprod,ha',hb'] at hh
  exact hh

theorem cellUnweightedMass_normalization {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hS : twistSpecialPrimes H Γ ⊆ i.1.1) :
    (recordQuotientNorm i.1)^(5/6:ℝ)*cellUnweightedMass R H Γ i =
      (∏' v : FinitePrime K, weightedLocalFactor hC (5/6) v) *
      (∏' v : FinitePrime K, localWeightedProbability hC (5/6) v (cellLocalEvent R H Γ i.1 i.2.1 v)).toReal := by
  let hSt := localRootStability_conductor R hR
  let (v : FinitePrime K) := localWeightedProbability_isProbability hC hSt
    (s:=5/6) (by norm_num) (by norm_num) v
  let f : FinitePrime K → ℝ≥0∞ := fun v => localPairHaar v (cellLocalEvent R H Γ i.1 i.2.1 v)
  let g : FinitePrime K → ℝ≥0∞ := fun v => localWeightedProbability hC (5/6) v (cellLocalEvent R H Γ i.1 i.2.1 v)
  let q : FinitePrime K → ℝ := fun v => primeNorm v^((5/6:ℝ)*(recordQuotient i.1 v:ℝ))
  have hf : ∀ v, f v ≤ 1 := fun _ => MeasureTheory.prob_le_one
  have hg : ∀ v, g v ≤ 1 := fun _ => MeasureTheory.prob_le_one
  have hq : HasProd q ((recordQuotientNorm i.1)^(5/6:ℝ)) := by
    have he : (recordQuotientNorm i.1)^(5/6:ℝ) = ∏ v ∈ i.1.1, q v := by
      unfold recordQuotientNorm
      rw [real_rpow_prod _ _ (fun v _ => pow_nonneg (primeNorm_pos v).le _) _]
      apply Finset.prod_congr rfl
      intro v _
      rw [← Real.rpow_natCast_mul (primeNorm_pos v).le,mul_comm]
    rw [he]
    apply hasProd_prod_of_ne_finset_one
    intro v hv
    simp [q,recordQuotient,hv]
  have h₁ := hq.mul (probabilityProduct_hasProd_real f hf)
  have h₂ := (weightedLocalFactor_product hC hSt (s:=5/6) (by norm_num) (by norm_num)).1.mul
      (probabilityProduct_hasProd_real g hg)
  have he : (fun v => weightedLocalFactor hC (5/6) v*(g v).toReal) = fun v => q v*(f v).toReal := by
    funext v
    exact weightedProbability_stratum_real hC hSt v _ _ (cellLocalEvent_measurable R H hR Γ _ _ v)
      (fun _ hp => cellLocalEvent_quotient R H Γ i.1 i.2.1 v _ hp hS)
  rw [he] at h₂
  exact h₁.unique h₂

end SelmerRank
