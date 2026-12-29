import SelmerRank.CubicShellAverage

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

def cubicShellSigned (q : CubicAdelicClass K) (g : CubicArchGroup K) : ℝ :=
  (cubicBodyTally a Z d q g T U).toReal -
    (cubicBodyTally a Z d q g T (-U)).toReal

include hInv hs hZ hdet hf ht in
theorem cubicBodyTally_measurable (q : CubicAdelicClass K) :
    Measurable (fun g => cubicBodyTally a Z d q g T U) := by
  simp_rw [fun g => cubicBodyTally_eq a Z d q hInv hs g T U (fun p hp => (ht p hp).2)]
  apply Measurable.tsum
  intro p
  let : Finite (CubicSolubleOrbits p.val) := hf p.val p.property
  exact (Measurable.tsum (fun o => cubicBodyOrbitTally_measurable a Z d hInv hZ hdet q o)).const_mul _

theorem cubicTorsion_card_ne_zero (p : Pair K) :
    Nat.card {P : (shortCurve p).toAffine.Point // 3 • P = 0} ≠ 0 := by
  let E := shortCurve p
  let : Finite (CubicFlex.Stabilizer E) := cubicSection_stabilizer_finite _ _
  let : Finite (CubicFlex.Torsion E) := Finite.of_equiv _ (CubicFlex.torsionEquiv E).symm
  let : Nonempty (CubicFlex.Torsion E) := ⟨⟨0,by simp⟩⟩
  exact Nat.card_pos.ne'

include hInv hs hZ hd hdet hf ht in
theorem cubicBodyTally_lintegral_ne_top (q : CubicAdelicClass K) :
    (∫⁻ g in (F q).F, cubicBodyTally a Z d q g T U ∂cubicArchHaarMeasure K) ≠ ⊤ := by
  have hb : cubicBodyAverage a Z d F T U ≠ ⊤ := by
    rw [cubicBodyAverage_eq a Z d hInv hZ hd hdet F hs T U hf ht,tsum_fintype]
    apply ENNReal.sum_ne_top.mpr
    intro p _
    let : Finite (CubicSolubleOrbits p.val) := hf _ p.property
    rw [cubicArithmeticOrbitCount_eq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.div_ne_top (by finiteness)
      (by exact_mod_cast cubicTorsion_card_ne_zero p.val))
  refine ENNReal.ne_top_of_tsum_ne_top (f:=fun q' : CubicAdelicClass K =>
    ∫⁻ g in (F q').F, cubicBodyTally a Z d q' g T U ∂cubicArchHaarMeasure K) ?_ q
  intro he
  apply hb
  rw [cubicBodyAverage,he,ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (cubicSmallWindow_haar d hd hdet).2)]

include hInv hs hZ hd hdet hf ht in
theorem cubicShellSigned_integral :
    (∀ q, IntegrableOn (cubicShellSigned a Z d T U q) (F q).F (cubicArchHaarMeasure K)) ∧
    (cubicBodyAverage a Z d F T U).toReal - (cubicBodyAverage a Z d F T (-U)).toReal =
      ((cubicArchHaarMeasure K).real (cubicSmallWindow K d))⁻¹ *
        ∑' q : CubicAdelicClass K,
          ∫ g in (F q).F, cubicShellSigned a Z d T U q g ∂cubicArchHaarMeasure K := by
  let μ := cubicArchHaarMeasure K
  let H := fun (u : Pair K → ℝ) (q : CubicAdelicClass K) (g : CubicArchGroup K) =>
    cubicBodyTally a Z d q g T u
  have hm (u q) : Measurable (H u q) :=
    cubicBodyTally_measurable a Z d hInv hs hZ hdet T u hf ht q
  have hn (u q) : (∫⁻ g in (F q).F, H u q g ∂μ) ≠ ⊤ :=
    cubicBodyTally_lintegral_ne_top a Z d hInv hs hZ hd hdet F T u hf ht q
  have hi (u q) : Integrable (fun g => (H u q g).toReal) (μ.restrict (F q).F) :=
    integrable_toReal_of_lintegral_ne_top (hm u q).aemeasurable (hn u q)
  refine ⟨fun q => (hi U q).sub (hi (-U) q),?_⟩
  have hh (u : Pair K → ℝ) :
      (cubicBodyAverage a Z d F T u).toReal =
        (μ.real (cubicSmallWindow K d))⁻¹ *
          ∑' q : CubicAdelicClass K, (∫⁻ g in (F q).F, H u q g ∂μ).toReal := by
    rw [cubicBodyAverage,ENNReal.toReal_mul,ENNReal.toReal_inv,←ENNReal.tsum_toReal_eq (hn u)]
    rfl
  let : Finite (CubicAdelicClass K) := cubicAdelicClass_finite
  let : Fintype (CubicAdelicClass K) := Fintype.ofFinite _
  rw [hh,hh,←mul_sub,tsum_fintype,tsum_fintype,tsum_fintype,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  unfold cubicShellSigned
  rw [integral_sub (hi U q) (hi (-U) q),integral_toReal (hm U q).aemeasurable
      (ae_lt_top (hm U q) (hn U q)),integral_toReal (hm (-U) q).aemeasurable
      (ae_lt_top (hm (-U) q) (hn (-U) q))]

end SelmerRank.CubicPoint
