import SelmerRank.CubicNonsection
import SelmerRank.CubicExactOrder
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open QuarticPoint CubicArchVolume CubicSiegel
variable {K : Type} [Field K] [NumberField K]
variable (a : IntegralContent K) (Z d : ℝ)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (hZ : 0 < Z) (hd : 0 < d)
    (hdet : ∀ v : InfinitePlace K, ∀ M : Mat3 v.Completion, cubicWindowBox d M → M.det ≠ 0)
    (F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q))
    (T : Finset (Pair K)) (U : Pair K → ℝ)
    (hf : ∀ p ∈ T, Finite (CubicSolubleOrbits p))
    (ht : ∀ p ∈ T, contentIdeal p = (a.val : NFFractionalIdeal K) ∧
      quarticShellSlice a Z (archPairOf p))


def cubicNonsectionPairTally (p : Pair K) (q : CubicAdelicClass K) (g : CubicArchGroup K) :=
  ∑' o : CubicSolubleOrbits p, if o.out.val.SectionEquivalent then 0 else cubicBodyOrbitTally a Z d q g o

def cubicNonsectionCount (p : Pair K) :=
  ∑' o : CubicSolubleOrbits p, if o.out.val.SectionEquivalent then 0 else
    ((Nat.card {P : (shortCurve p).toAffine.Point // 3 • P = 0} : ℝ≥0∞)⁻¹)

include hInv hZ hdet in
theorem cubicNonsectionPairTally_measurable (p : Pair K) [Finite (CubicSolubleOrbits p)] (q : CubicAdelicClass K) :
    Measurable (cubicNonsectionPairTally a Z d p q) := by
  apply Measurable.tsum
  intro o
  split
  · exact measurable_const
  · exact cubicBodyOrbitTally_measurable a Z d hInv hZ hdet q o

def cubicNonsectionAverage (F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q))
    (T : Finset (Pair K)) (U : Pair K → ℝ) : ℝ≥0∞ :=
  (cubicArchHaarMeasure K (cubicSmallWindow K d))⁻¹ *
    ∑' q : CubicAdelicClass K, ∫⁻ g in (F q).F, cubicNonsectionTally a Z d q g T U ∂cubicArchHaarMeasure K

include hInv hZ hd hdet in
theorem cubicNonsectionCount_body (p : Pair K) [Finite (CubicSolubleOrbits p)]
    (ha : contentIdeal p = (a.val : NFFractionalIdeal K)) :
    (cubicArchHaarMeasure K (cubicSmallWindow K d))⁻¹ *
      (∑' q : CubicAdelicClass K, ∫⁻ g in (F q).F, cubicNonsectionPairTally a Z d p q g ∂cubicArchHaarMeasure K) =
      cubicNonsectionCount p := by
  unfold cubicNonsectionPairTally cubicNonsectionCount
  simp_rw [fun q => lintegral_tsum (μ:=(cubicArchHaarMeasure K).restrict (F q).F)
    (fun o : CubicSolubleOrbits p => show AEMeasurable (fun g => if o.out.val.SectionEquivalent then 0
      else cubicBodyOrbitTally a Z d q g o) _ from by
      split
      · exact aemeasurable_const
      · exact (cubicBodyOrbitTally_measurable a Z d hInv hZ hdet q o).aemeasurable)]
  rw [ENNReal.tsum_comm,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro o
  by_cases he : o.out.val.SectionEquivalent
  · simp [he]
  simp only [ite_eq_right he]
  obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
  obtain ⟨hn,hp,hs⟩ := o.out.property
  have hm := cubicShellOrbitMass hInv o.out.val hn a (by rw [hp]; exact ha) hs F
    (cubicShellScale K Z) d (cubicShellScale_pos (K:=K) Z hZ) hdet
  rw [hp] at hm
  unfold cubicBodyOrbitTally
  rw [hm,CubicDescent.normalizedStabilizer_card v₀ (hInv v₀) _ hn,hp,div_eq_mul_inv,←mul_assoc]
  obtain ⟨h₀,htop⟩ := cubicSmallWindow_haar d hd hdet
  rw [ENNReal.inv_mul_cancel h₀ htop,one_mul]

include hInv hs hZ hd hdet hf ht in
theorem cubicNonsectionAverage_eq :
    cubicNonsectionAverage a Z d F T U =
      ∑' p : T, ENNReal.ofReal (U p.val) * cubicNonsectionCount p.val := by
  let : ∀ p : T, Finite (CubicSolubleOrbits p.val) := fun p => hf p.val p.property
  have e (q : CubicAdelicClass K) :
      (∫⁻ g in (F q).F, cubicNonsectionTally a Z d q g T U ∂cubicArchHaarMeasure K) =
      ∑' p : T, ENNReal.ofReal (U p.val) *
        (∫⁻ g in (F q).F, cubicNonsectionPairTally a Z d p.val q g ∂cubicArchHaarMeasure K) := by
    simp_rw [fun g => cubicNonsectionTally_eq a Z d q hInv hs g T U (fun p hp => (ht p hp).2)]
    have hh (p : T) := cubicNonsectionPairTally_measurable a Z d hInv hZ hdet p.val q
    refine (lintegral_tsum (μ:=(cubicArchHaarMeasure K).restrict (F q).F)
      (fun p : T => ((hh p).const_mul (ENNReal.ofReal (U p.val))).aemeasurable)).trans ?_
    exact tsum_congr fun p => lintegral_const_mul _ (hh p)
  unfold cubicNonsectionAverage
  simp_rw [e]
  rw [ENNReal.tsum_comm,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  rw [←cubicNonsectionCount_body a Z d hInv hZ hd hdet F p.val (ht p.val p.property).1,
    ENNReal.tsum_mul_left,mul_left_comm]

include hInv hs hZ hdet hf ht in
theorem cubicNonsectionTally_measurable (q : CubicAdelicClass K) :
    Measurable (fun g => cubicNonsectionTally a Z d q g T U) := by
  simp_rw [fun g => cubicNonsectionTally_eq a Z d q hInv hs g T U (fun p hp => (ht p hp).2)]
  apply Measurable.tsum
  intro p
  let : Finite (CubicSolubleOrbits p.val) := hf p.val p.property
  exact (cubicNonsectionPairTally_measurable a Z d hInv hZ hdet p.val q).const_mul _

include hInv hs hZ hd hdet hf ht in
theorem cubicNonsectionTally_lintegral_ne_top (q : CubicAdelicClass K) :
    (∫⁻ g in (F q).F, cubicNonsectionTally a Z d q g T U ∂cubicArchHaarMeasure K) ≠ ⊤ := by
  have hb : cubicNonsectionAverage a Z d F T U ≠ ⊤ := by
    rw [cubicNonsectionAverage_eq a Z d hInv hs hZ hd hdet F T U hf ht,tsum_fintype]
    apply ENNReal.sum_ne_top.mpr
    intro p _
    let : Finite (CubicSolubleOrbits p.val) := hf _ p.property
    let : Fintype (CubicSolubleOrbits p.val) := Fintype.ofFinite _
    rw [cubicNonsectionCount,tsum_fintype]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun o _ => by
      split
      · exact ENNReal.zero_ne_top
      · exact ENNReal.inv_ne_top.mpr (by exact_mod_cast cubicTorsion_card_ne_zero p.val))
  refine ENNReal.ne_top_of_tsum_ne_top (f:=fun q' : CubicAdelicClass K =>
    ∫⁻ g in (F q').F, cubicNonsectionTally a Z d q' g T U ∂cubicArchHaarMeasure K) ?_ q
  intro he
  apply hb
  rw [cubicNonsectionAverage,he,ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (cubicSmallWindow_haar d hd hdet).2)]

include hInv hs hZ hd hdet hf ht in
theorem cubicNonsectionSigned_integral :
    (∀ q, IntegrableOn (cubicNonsectionSigned a Z d q T U) (F q).F (cubicArchHaarMeasure K)) ∧
    (cubicNonsectionAverage a Z d F T U).toReal - (cubicNonsectionAverage a Z d F T (-U)).toReal =
      ((cubicArchHaarMeasure K).real (cubicSmallWindow K d))⁻¹ *
        ∑' q : CubicAdelicClass K,
          ∫ g in (F q).F, cubicNonsectionSigned a Z d q T U g ∂cubicArchHaarMeasure K := by
  let μ := cubicArchHaarMeasure K
  let H := fun (u : Pair K → ℝ) (q : CubicAdelicClass K) (g : CubicArchGroup K) =>
    cubicNonsectionTally a Z d q g T u
  have hm (u q) : Measurable (H u q) :=
    cubicNonsectionTally_measurable a Z d hInv hs hZ hdet T u hf ht q
  have hn (u q) : (∫⁻ g in (F q).F, H u q g ∂μ) ≠ ⊤ :=
    cubicNonsectionTally_lintegral_ne_top a Z d hInv hs hZ hd hdet F T u hf ht q
  have hi (u q) : Integrable (fun g => (H u q g).toReal) (μ.restrict (F q).F) :=
    integrable_toReal_of_lintegral_ne_top (hm u q).aemeasurable (hn u q)
  refine ⟨fun q => (hi U q).sub (hi (-U) q),?_⟩
  have hh (u : Pair K → ℝ) :
      (cubicNonsectionAverage a Z d F T u).toReal =
        (μ.real (cubicSmallWindow K d))⁻¹ *
          ∑' q : CubicAdelicClass K, (∫⁻ g in (F q).F, H u q g ∂μ).toReal := by
    rw [cubicNonsectionAverage,ENNReal.toReal_mul,ENNReal.toReal_inv,←ENNReal.tsum_toReal_eq (hn u)]
    rfl
  let : Finite (CubicAdelicClass K) := cubicAdelicClass_finite
  let : Fintype (CubicAdelicClass K) := Fintype.ofFinite _
  rw [hh,hh,←mul_sub,tsum_fintype,tsum_fintype,tsum_fintype,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  unfold cubicNonsectionSigned
  rw [integral_sub (hi U q) (hi (-U) q),integral_toReal (hm U q).aemeasurable
      (ae_lt_top (hm U q) (hn U q)),integral_toReal (hm (-U) q).aemeasurable
      (ae_lt_top (hm (-U) q) (hn (-U) q))]

theorem cubicNonsectionCount_real (v₀ : FinitePrime K) (hv : FisherCubicDiscriminantInvariant v₀)
    (p : Pair K) [Finite (CubicSolubleOrbits p)] :
    (cubicNonsectionCount p).toReal = cubicNonsectionOrbitCount p := by
  let W := fun o : CubicSolubleOrbits p => if o.out.val.SectionEquivalent then 0 else
    ((Nat.card {P : (shortCurve p).toAffine.Point // 3 • P = 0} : ℝ≥0∞)⁻¹)
  have hw : Function.support W ⊆ Set.range (Subtype.val : CubicNonsectionOrbits p → _) := by
    intro o ho
    exact ⟨⟨o,fun h => ho (ite_eq_left h)⟩,rfl⟩
  let : Fintype (CubicNonsectionOrbits p) := Fintype.ofFinite _
  change (∑' o, W o).toReal = _
  rw [←Subtype.val_injective.tsum_eq hw, cubicNonsectionOrbitCount_eq v₀ hv p]
  have he (o : CubicNonsectionOrbits p) : W o.val =
      ((Nat.card {P : (shortCurve p).toAffine.Point // 3 • P = 0} : ℝ≥0∞)⁻¹) :=
    ite_eq_right o.property
  simp_rw [he]
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_natCast,ENNReal.toReal_inv,ENNReal.toReal_natCast,Nat.card_eq_fintype_card (α:=CubicNonsectionOrbits p)]
  rfl

theorem cubicNonsectionAverage_signed
    (a : IntegralContent K) (Z d : ℝ)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (hZ : 0 < Z) (hd : 0 < d)
    (hdet : ∀ v : InfinitePlace K, ∀ M : Mat3 v.Completion, cubicWindowBox d M → M.det ≠ 0)
    (F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q))
    (T : Finset (Pair K)) (U : Pair K → ℝ)
    (hf : ∀ p ∈ T, Finite (CubicSolubleOrbits p))
    (ht : ∀ p ∈ T, contentIdeal p = (a.val : NFFractionalIdeal K) ∧
      quarticShellSlice a Z (archPairOf p)) :
    (∀ q, IntegrableOn (cubicNonsectionSigned a Z d q T U) (F q).F (cubicArchHaarMeasure K)) ∧
    cubicNonsectionOrbitSum T U =
      ((cubicArchHaarMeasure K).real (cubicSmallWindow K d))⁻¹ *
        ∑' q : CubicAdelicClass K, ∫ g in (F q).F, cubicNonsectionSigned a Z d q T U g ∂cubicArchHaarMeasure K := by
  obtain ⟨hi,he⟩ := cubicNonsectionSigned_integral a Z d hInv hs hZ hd hdet F T U hf ht
  refine ⟨hi,Eq.trans ?_ he⟩
  obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
  have htop (p : T) : cubicNonsectionCount p.val ≠ ⊤ := by
    let : Finite (CubicSolubleOrbits p.val) := hf p.val p.property
    let : Fintype (CubicSolubleOrbits p.val) := Fintype.ofFinite _
    rw [cubicNonsectionCount,tsum_fintype]
    apply ENNReal.sum_ne_top.mpr
    intro o _
    split
    · exact ENNReal.zero_ne_top
    · exact ENNReal.inv_ne_top.mpr (by exact_mod_cast cubicTorsion_card_ne_zero p.val)
  rw [cubicNonsectionAverage_eq a Z d hInv hs hZ hd hdet F T U hf ht,
    cubicNonsectionAverage_eq a Z d hInv hs hZ hd hdet F T (-U) hf ht,
    tsum_fintype,tsum_fintype,ENNReal.toReal_sum (fun p _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htop p)),
    ENNReal.toReal_sum (fun p _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htop p)),←Finset.sum_sub_distrib]
  rw [cubicNonsectionOrbitSum_eq,←Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun p _ => ?_
  let : Finite (CubicSolubleOrbits p.val) := hf p.val p.property
  rw [←cubicNonsectionCount_real v₀ (hInv v₀) p.val,ENNReal.toReal_mul,ENNReal.toReal_mul,←sub_mul,ENNReal.toReal_ofReal',ENNReal.toReal_ofReal',Pi.neg_apply]
  rcases le_total 0 (U p.val) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

end SelmerRank.CubicPoint
