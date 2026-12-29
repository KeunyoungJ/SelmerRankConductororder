import SelmerRank.QuarticBodyTorsionSaving
import SelmerRank.QuarticBodySigned
import SelmerRank.HigherBrauerOrbits

/-! Level two with splitting obtained by scalar Brauer restriction. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank.QuarticDescent
variable {K : Type} [Field K] [NumberField K]

theorem arithmeticOrbitCount_nonneg_le_exactOrder_brauer (p : Pair K) (hm : HigherRecord.BrauerRestrictionInput K)
    [Finite (SelmerClasses (shortCurve (pairClass p).out) 2)] (hp : ∀ v,0≤contentOrder v p) :
    0≤arithmeticOrbitCount p ∧ arithmeticOrbitCount p≤classExactOrderCount 2 (pairClass p) := by
  obtain ⟨hfin,he⟩ := orbitCount_eq_brauer p hm
  let : Finite (SolubleOrbits p) := hfin
  let : Fintype (SolubleOrbits p) := Fintype.ofFinite _
  have h (o : SolubleOrbits p) : 0≤quarticActualOrbitMass o.out.val.val ∧
      quarticActualOrbitMass o.out.val.val≤1 := by
    rw [(quarticActualOrbitMass_eq p o.out.val o.out.property.1 hp).2]
    refine ⟨by positivity,?_⟩
    by_cases hT : Nat.card {P : (shortCurve p).toAffine.Point // 2 • P=0}=0
    · simp [hT]
    · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hT)]
      exact_mod_cast Nat.pos_of_ne_zero hT
  constructor
  · rw [arithmeticOrbitCount,finsum_eq_sum_of_fintype]
    exact Finset.sum_nonneg (fun o _=>(h o).1)
  rw [←he,arithmeticOrbitCount,finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card]
  calc
    _ ≤ ∑ _ : SolubleOrbits p,(1:ℝ) := Finset.sum_le_sum (fun o _=>(h o).2)
    _ = _ := by simp

theorem arithmeticAllTorsionOrbitShell_error_brauer (hC : LocalConductorInput K)
    (hHM : HigherRecord.BrauerRestrictionInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C)
    (negative : IsoClass K→Bool) (hF : FiniteCutoffs ((actualConductorData hC).family negative))
    (U : ℝ→IsoClass K→ℝ) (hU : ∀ X E,|U X E|≤1) :
    ∃ D : ℝ, 0≤D ∧ ∀ (c : ClassGroup (𝓞 K)) (X Z : ℝ), 2≤Z →
      |arithmeticAllTorsionOrbitShell hC U c X Z-arithmeticOrbitShell hC U c X Z| ≤
        D*Z^(7/12:ℝ) := by
  let W := actualConductorData hC
  let F := W.family negative
  let M := (496:ℝ)^Module.finrank ℚ K
  have hfin := (actualUniformSelmer_bounds_of_local_inertia W negative C hf
    (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  obtain ⟨D,hD,hbound⟩ := heightTorsion_weighted_actualMultiplication hC hR hI C hf negative hF
    (m:=2) (j:=2) (by decide) (by decide) (by decide) (by decide) (ε:=1/12) (by norm_num)
  refine ⟨(Units.torsionOrder K:ℝ)/2 * D*2^(7/12:ℝ),by positivity,?_⟩
  intro c X Z hZ
  have hZ₀ : 0≤Z := by linarith
  let w (E : IsoClass K) : ℝ := if rationalTorsionException 2 E then selmerSize F 2 E else 0
  let R := exactRawSample hC (chosenContent c) X (2*Z)
  let S := R \ exactRawSample hC (chosenContent c) X Z
  let T := (centralSample F hF correctedHeight X (2*Z)).filter (fun E=>classContent E=c)
  let V := heightTorsionSample 2 F hF M (2*Z)
  have hw (E : IsoClass K) : 0≤w E := by unfold w; split_ifs <;> positivity
  have hTV : T.filter (rationalTorsionException 2) ⊆ V := by
    intro E hE
    obtain ⟨hT,hE⟩ := Finset.mem_filter.mp hE
    have ⟨_,hreg,hH⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hT).1
    exact Finset.mem_filter.mpr ⟨(heightSample_mem F hF M (by positivity)
      (conductor_le_height hC) (by linarith) E).mpr hH.le,hreg,hE⟩
  rw [arithmeticOrbitShell_eq_sum_sdiff hC U c X Z hZ₀,arithmeticAllTorsionOrbitShell,
    ←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ q ∈ S,w (pairClass q) := by
      apply Finset.sum_le_sum
      intro q hq
      by_cases ht : rationalTorsionException 2 (pairClass q)
      · let : Finite (SelmerClasses (shortCurve (pairClass q).out) 2) :=
          hfin 2 (by decide) (by decide) (pairClass q)
        have hp := rawSample_content_nonnegative hC (chosenContent c) X (2*Z) q (Finset.mem_sdiff.mp hq).1
        have ho := arithmeticOrbitCount_nonneg_le_exactOrder_brauer q hHM hp
        rw [ite_eq_left ht,sub_zero,abs_mul,abs_of_nonneg ho.1,show w (pairClass q)=_ from ite_eq_left ht]
        apply (mul_le_of_le_one_left ho.1 (hU X _)).trans (ho.2.trans ?_)
        change (exactOrderCount (shortCurve (pairClass q).out) 2:ℝ) ≤
          (Nat.card (SelmerClasses (shortCurve (pairClass q).out) 2):ℝ)
        exact_mod_cast exactOrderCount_le (shortCurve (pairClass q).out) 2
      · simp [ht,w]
    _ ≤ ∑ q∈R,w (pairClass q) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun q _ _=>hw (pairClass q))
    _ = ((Units.torsionOrder K:ℝ)/2) * ∑ E ∈ T,w E := by
      have he := exactRawSample_weighted hC negative hF c X (2*Z) w
      change 2*(∑ q∈R,w (pairClass q))=(Units.torsionOrder K:ℝ)*∑ E∈T,w E at he
      linarith
    _ ≤ ((Units.torsionOrder K:ℝ)/2) * ∑ E ∈ V,selmerSize F 2 E := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [←Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hTV (fun _ _ _=>by positivity)
    _ ≤ ((Units.torsionOrder K:ℝ)/2)* (D*(2*Z)^(1/2+1/12:ℝ)) :=
      mul_le_mul_of_nonneg_left (hbound (2*Z) (by linarith)) (by positivity)
    _ = _ := by
      rw [show (1/2+1/12:ℝ)=7/12 by norm_num,Real.mul_rpow (by norm_num) hZ₀]
      ring

end SelmerRank.QuarticDescent

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]

theorem arithmeticOrbitShell_body_brauer (hC : LocalConductorInput K)
    (hm : HigherRecord.BrauerRestrictionInput K)
    (hfin : ∀ E : IsoClass K, Finite (SelmerClasses (shortCurve E.out) 2))
    (U : ℝ → IsoClass K → ℝ) (c : ClassGroup (𝓞 K)) (X Z : ℝ) (hZ : 0 < Z)
    (F : QuarticAdelicClass K → Set (QuarticArchGroup K))
    (hF : ∀ q, IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K)) :
    let a := chosenContent c
    let T := quarticBodySample hC a X Z
    arithmeticOrbitShell hC U c X Z =
      (quarticBodyAverage a Z hZ F T (U X ∘ pairClass)).toReal -
        (quarticBodyAverage a Z hZ F T ((-U X) ∘ pairClass)).toReal := by
  intro a T
  have hf (p : Pair K) (_ : p ∈ T) : Finite (SolubleOrbits p) := by
    let : Finite (SelmerClasses (shortCurve (pairClass p).out) 2) := hfin (pairClass p)
    exact (orbitCount_eq_brauer p hm).1
  have ht (p : Pair K) (hp : p ∈ T) :
      contentIdeal p = (a.val : NFFractionalIdeal K) ∧ quarticShellSlice a Z (archPairOf p) := by
    have h := (quarticBodySample_mem hC a X Z p).mp hp
    exact ⟨h.1,h.2.1⟩
  have hnn (p : T) : 0 ≤ arithmeticOrbitCount p.val := by
    let : Finite (SolubleOrbits p.val) := hf _ p.property
    have h := (quarticBodySample_mem hC a X Z p.val).mp p.property
    rw [arithmeticOrbitCount_eq p.val (fun v => by
      rw [←contentIdeal_count,h.1]
      exact contentAt_nonneg a v) h.2.2.2]
    positivity
  have e (u : Pair K → ℝ) :
      (quarticBodyAverage a Z hZ F T u).toReal =
        ∑ p : T, (ENNReal.ofReal (u p.val)).toReal * arithmeticOrbitCount p.val := by
    rw [quarticBodyAverage_eq a Z hZ F hF T u hf ht,tsum_fintype,
      ENNReal.toReal_sum (fun p _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun p _ => by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hnn p)]
  rw [e,e,←Finset.sum_sub_distrib,quarticBodySample_sum hC X Z hZ]
  rw [Finset.sum_subtype T (fun _ => Iff.rfl)]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Function.comp_apply,Pi.neg_apply,←sub_mul]
  rw [ENNReal.toReal_ofReal',ENNReal.toReal_ofReal']
  rcases le_total 0 (U X (pairClass p.val)) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

end SelmerRank.QuarticPoint

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]

variable (hC : LocalConductorInput K) (X : ℝ) (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z)
variable (F : QuarticAdelicClass K → Set (QuarticArchGroup K))
  (hF : ∀ q, IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K))
include hF
theorem arithmeticOrbitShell_signed_brauer (hm : HigherRecord.BrauerRestrictionInput K)
    (hfin : ∀ E : IsoClass K, Finite (SelmerClasses (shortCurve E.out) 2))
    (U : ℝ → IsoClass K → ℝ) (c : ClassGroup (𝓞 K)) :
    let a := chosenContent c
    (∀ q, IntegrableOn (quarticBodySigned hC X a Z hZ (U X) q) (F q) (quarticArchHaarMeasure K)) ∧
    arithmeticOrbitShell hC U c X Z =
      ((quarticArchHaarMeasure K).real (quarticArchSmallWindow K))⁻¹ *
        ∑' q : QuarticAdelicClass K,
          ∫ g in F q, quarticBodySigned hC X a Z hZ (U X) q g ∂quarticArchHaarMeasure K := by
  intro b
  have hf (p : Pair K) (_ : p ∈ quarticBodySample hC b X Z) : Finite (SolubleOrbits p) := by
    let : Finite (SelmerClasses (shortCurve (pairClass p).out) 2) := hfin (pairClass p)
    exact (orbitCount_eq_brauer p hm).1
  have h := quarticBodySigned_integral hC X b Z hZ F hF (U X) hf
  exact ⟨h.1,(arithmeticOrbitShell_body_brauer hC hm hfin U c X Z hZ F hF).trans h.2⟩

end SelmerRank.QuarticPoint

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]

theorem quarticBodyTorsionMass_integral_saving_brauer (hC : LocalConductorInput K)
    (hHM : HigherRecord.BrauerRestrictionInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C)
    (negative : IsoClass K→Bool) (hCut : FiniteCutoffs ((actualConductorData hC).family negative)) :
    ∃ D : ℝ, 0≤D ∧ ∀ (c : ClassGroup (𝓞 K)) (Z : ℝ) (hZ : 2≤Z)
      (F : QuarticAdelicClass K→Set (QuarticArchGroup K)),
      (∀ q,IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K)) →
      (∑' q : QuarticAdelicClass K,∫⁻ g in F q, ENNReal.ofReal
        (quarticBodyTorsionMass (chosenContent c) Z (by linarith) q g) ∂quarticArchHaarMeasure K) ≤
      quarticArchHaarMeasure K (quarticArchSmallWindow K) * ENNReal.ofReal (D*Z^(7/12:ℝ)) := by
  let U (_ : ℝ) (E : IsoClass K) : ℝ := if rationalTorsionException 2 E then 1 else 0
  have hU (X : ℝ) (E : IsoClass K) : |U X E|≤1 := by
    unfold U
    split_ifs <;> norm_num
  obtain ⟨D,hD,hb⟩ := arithmeticAllTorsionOrbitShell_error_brauer hC hHM hR hI C hf negative hCut U hU
  refine ⟨D,hD,?_⟩
  intro c Z hZ F hF
  let a := chosenContent c
  let X := (496:ℝ)^Module.finrank ℚ K*(2*Z)
  let T := quarticTorsionBodySample hC a Z
  let hZp : 0<Z := zero_lt_one.trans_le ((by norm_num : (1:ℝ)≤2).trans hZ)
  let H := quarticArchHaarMeasure K
  let W := H (quarticArchSmallWindow K)
  have hf' := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) negative C hf
      (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  have ht₀ (p : Pair K) (hp : p∈T) : Finite (SolubleOrbits p) := by
    let : Finite (SelmerClasses (shortCurve (pairClass p).out) 2) :=
      hf' 2 (by decide) (by decide) (pairClass p)
    exact (orbitCount_eq_brauer p hHM).1
  have ht₁ (p : Pair K) (hp : p∈T) := (quarticTorsionBodySample_mem hC a Z p).1 hp
  have havg := quarticBodyAverage_eq a Z hZp F hF T (fun _=>1) ht₀
      (fun p hp=>⟨(ht₁ p hp).1,(ht₁ p hp).2.1⟩)
  have hzero : arithmeticOrbitShell hC U c X Z=0 := by
    have h (p : Pair K) : (if rationalTorsionException 2 (pairClass p) then 0
        else U X (pairClass p)*arithmeticOrbitCount p)=0 := by
      by_cases ht : rationalTorsionException 2 (pairClass p) <;> simp [ht,U]
    simp [arithmeticOrbitShell,h]
  have hsum : arithmeticAllTorsionOrbitShell hC U c X Z=∑ p∈T,arithmeticOrbitCount p := by
    unfold arithmeticAllTorsionOrbitShell T quarticTorsionBodySample
    dsimp only
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : rationalTorsionException 2 (pairClass p) <;> simp [U,h]
  have hcount (p : Pair K) (hp : p∈T) : 0≤arithmeticOrbitCount p := by
    let : Finite (SelmerClasses (shortCurve (pairClass p).out) 2) :=
      hf' 2 (by decide) (by decide) (pairClass p)
    exact (arithmeticOrbitCount_nonneg_le_exactOrder_brauer p hHM (fun v=>by
      rw [←contentIdeal_count,(ht₁ p hp).1]
      exact contentAt_nonneg a v)).1
  have ha : W⁻¹*(∑' q : QuarticAdelicClass K,∫⁻ g in F q,
      ENNReal.ofReal (quarticBodyTorsionMass a Z hZp q g) ∂H)=
        ENNReal.ofReal (arithmeticAllTorsionOrbitShell hC U c X Z) := by
    simp only [quarticBodyTorsionMass_tally hC]
    change quarticBodyAverage a Z hZp F T (fun _=>1)=_
    rw [havg,hsum,
      ENNReal.ofReal_sum_of_nonneg hcount]
    simp only [ENNReal.ofReal_one,one_mul,tsum_fintype]
    exact Finset.sum_attach T (fun p=>ENNReal.ofReal (arithmeticOrbitCount p))
  have hb' := hb c X Z hZ
  rw [hzero,sub_zero] at hb'
  have hg := (le_abs_self (arithmeticAllTorsionOrbitShell hC U c X Z)).trans hb'
  let E := ∑' q : QuarticAdelicClass K,∫⁻ g in F q,
      ENNReal.ofReal (quarticBodyTorsionMass a Z hZp q g) ∂H
  have hcancel : W*W⁻¹=1 := ENNReal.mul_inv_cancel
    (quarticArchSmallWindow_haar (K:=K)).1 (quarticArchSmallWindow_haar (K:=K)).2
  change E≤W*_
  calc
    E = W*(W⁻¹*E) := by rw [←mul_assoc,hcancel,one_mul]
    _ ≤ _ := mul_le_mul' le_rfl (ha.le.trans (ENNReal.ofReal_le_ofReal hg))

end SelmerRank.QuarticPoint
