import SelmerRank.QuarticBodyComparison
import SelmerRank.QuarticBodyRootSaving
import SelmerRank.QuarticArithmeticTorsion

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]

def quarticTorsionBodySample (hC : LocalConductorInput K) (a : IntegralContent K) (Z : ℝ) :
    Finset (Pair K) :=
  let X := (496:ℝ)^Module.finrank ℚ K*(2*Z)
  (exactRawSample hC a X (2*Z) \ exactRawSample hC a X Z).filter
    (fun p=>rationalTorsionException 2 (pairClass p))

theorem quarticTorsionBodySample_mem (hC : LocalConductorInput K) (a : IntegralContent K)
    (Z : ℝ) (p : Pair K) :
    p∈quarticTorsionBodySample hC a Z ↔ contentIdeal p=(a.val:NFFractionalIdeal K) ∧
      quarticShellSlice a Z (archPairOf p) ∧ rationalTorsionException 2 (pairClass p) := by
  have h (hc : contentIdeal p=(a.val:NFFractionalIdeal K)) :
      archPairHeight (archPairOf p)/(excessNorm a)^12=correctedHeight (pairClass p) := by
    rw [archPairHeight_pair]
    simpa [pairHeightAt,excessNorm,pairClass] using pairHeightAt_eq a 1 p (by simpa using hc)
  simp only [quarticTorsionBodySample,Finset.mem_filter,Finset.mem_sdiff,exactRawSample_mem,quarticShellSlice_iff]
  constructor
  · rintro ⟨⟨⟨hA,hB,hU,hc,hH,hX⟩,hL⟩,ht⟩
    rw [h hc]
    exact ⟨hc,⟨⟨archRegular_pair p hA hB,(archUnitRegion_pair p).2 hU⟩,
      le_of_not_gt (fun hh=>hL ⟨hA,hB,hU,hc,hh,hX⟩),hH⟩,ht⟩
  · rintro ⟨hc,⟨⟨hr,hu⟩,hl,hh⟩,ht⟩
    rw [h hc] at hl hh
    let v : InfinitePlace K := Classical.choice inferInstance
    have hv := hr v
    simp only [archPairOf,NumberField.mixedEmbedding.normAtPlace_apply] at hv
    have hX := (conductor_le_height hC (pairClass p)).trans_lt
      (mul_lt_mul_of_pos_left hh (by positivity : 0<(496:ℝ)^Module.finrank ℚ K))
    exact ⟨⟨⟨InfinitePlace.pos_iff.mp hv.1,InfinitePlace.pos_iff.mp hv.2.1,
      (archUnitRegion_pair p).mp hu,hc,hh,hX⟩,fun h=>hl.not_gt h.2.2.2.2.1⟩,ht⟩

def quarticBodyTorsionMass (a : IntegralContent K) (Z : ℝ) (hZ : 0<Z)
    (q : QuarticAdelicClass K) (g : QuarticArchGroup K) : ℝ :=
  ∑ x ∈ (quarticBodyPoints a Z hZ q g).filter (fun x=>¬ x.val.projectiveRoots.Nonempty ∧
      ∃ hn : x.val.nonsingular, rationalTorsionException 2 (pairClass (quarticNormalizedPair x.val hn))),
    quarticBodyArchWeight a Z hZ g x.val * quarticFullVectorWeight a (quarticBodyVector q x)

theorem quarticBodyExceptionMass_decompose (a : IntegralContent K) (Z : ℝ) (hZ : 0<Z)
    (q : QuarticAdelicClass K) (g : QuarticArchGroup K) :
    quarticBodyExceptionMass a Z hZ q g=quarticBodyRootMass a Z hZ q g+quarticBodyTorsionMass a Z hZ q g := by
  simp only [quarticBodyExceptionMass,quarticBodyRootMass,quarticBodyTorsionMass,Finset.sum_filter,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hr : x.val.projectiveRoots.Nonempty <;> simp [quarticBodyExceptional,hr]

theorem quarticBodyTorsionMass_tally (hC : LocalConductorInput K) (a : IntegralContent K)
    (Z : ℝ) (hZ : 0<Z) (q : QuarticAdelicClass K) (g : QuarticArchGroup K) :
    ENNReal.ofReal (quarticBodyTorsionMass a Z hZ q g)=
      quarticBodyTally a Z hZ q g (quarticTorsionBodySample hC a Z) (fun _=>1) := by
  rw [quarticBodyTorsionMass,Finset.sum_filter,quarticBodyTally_finite]
  have h (x : QuarticBodyPoint q) (hx : x∈quarticBodyPoints a Z hZ q g) :=
    quarticBodyPoints_regular a Z hZ q g x hx
  rw [ENNReal.ofReal_sum_of_nonneg (fun x hx=>by
    split_ifs
    · exact mul_nonneg (quarticBodyArchWeight_mem a Z hZ g x.val).1
        (quarticBodyVector_weight_mem q x a (h x hx)).1
    · exact le_rfl)]
  apply Finset.sum_congr rfl
  intro x hx
  let w := quarticFullVectorWeight a (quarticBodyVector q x)
  let L := quarticBodyArchWeight a Z hZ g x.val
  let hn := h x hx
  let p := quarticNormalizedPair x.val hn
  by_cases h₀ : w=0
  · simp [quarticBodyTerm,show quarticFullVectorWeight a (quarticBodyVector q x)=0 from h₀]
  by_cases h₁ : L=0
  · simp [quarticBodyTerm,show quarticBodyArchWeight a Z hZ g x.val=0 from h₁]
  obtain ⟨hp,_,_⟩ := quarticBodyArchWeight_support h₁
  have hc := (quarticBodyVector_weight_ne_zero q x a hn h₀).1
  have hp' : quarticShellSlice a Z (archPairOf p) := hp
  have he : p∈quarticTorsionBodySample hC a Z ↔ rationalTorsionException 2 (pairClass p) := by
    rw [quarticTorsionBodySample_mem]
    exact ⟨fun h=>h.2.2,fun h=>⟨hc,hp',h⟩⟩
  have hT : (∃ hn : x.val.nonsingular,rationalTorsionException 2
      (pairClass (quarticNormalizedPair x.val hn))) ↔ rationalTorsionException 2 (pairClass p) :=
    ⟨by rintro ⟨_,h⟩; exact h,fun h=>⟨hn,h⟩⟩
  rw [quarticBodyTerm,quarticBodyGate,dite_eq_left hn]
  have hg : (p∈quarticTorsionBodySample hC a Z ∧ ¬ x.val.projectiveRoots.Nonempty) ↔
      (¬ x.val.projectiveRoots.Nonempty ∧ ∃ hn : x.val.nonsingular,
        rationalTorsionException 2 (pairClass (quarticNormalizedPair x.val hn))) := by
    rw [he,hT,and_comm]
  by_cases ht : p∈quarticTorsionBodySample hC a Z ∧ ¬ x.val.projectiveRoots.Nonempty
  · rw [ite_eq_left ht,ite_eq_left (hg.1 ht),ENNReal.ofReal_one,one_mul,ENNReal.ofReal_mul
      (quarticBodyArchWeight_mem a Z hZ g x.val).1,mul_comm]
  · rw [ite_eq_right ht,ite_eq_right (mt hg.2 ht),ENNReal.ofReal_zero,zero_mul]

theorem quarticBodyTorsionMass_integral_saving (hC : LocalConductorInput K)
    (hHM : HasseMinkowskiTernaryInput K) (hR : ReductionLawInput K)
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
  obtain ⟨D,hD,hb⟩ := arithmeticAllTorsionOrbitShell_error hC hHM hR hI C hf negative hCut U hU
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
    exact (orbitCount_eq p hHM).1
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
    exact (arithmeticOrbitCount_nonneg_le_exactOrder p hHM (fun v=>by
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
