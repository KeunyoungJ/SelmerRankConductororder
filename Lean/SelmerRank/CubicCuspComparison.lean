import SelmerRank.CubicSectionMass

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open QuarticPoint CubicSiegel
variable {K : Type} [Field K] [NumberField K]
variable (a : IntegralContent K) (Z d : ℝ) (q : CubicAdelicClass K)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hZ : 0 < Z) (T : Finset (Pair K)) (U : Pair K → ℝ) (hU : ∀ p, |U p| ≤ 1)

include hU in
theorem cubicSignedPoint_bound (g : CubicArchGroup K) (x : CubicBodyPoint q) :
    ENNReal.ofReal |cubicSignedPoint a Z d T U q g x| ≤
      ENNReal.ofReal (cubicFullVectorWeight a (cubicBodyVector q x)) * cubicBodyArchWeight a Z d g x.val := by
  have hgate : |cubicBodyGate T U x.val| ≤ 1 := by
    unfold cubicBodyGate
    split_ifs <;> simp [hU]
  have hfin := (cubicFullVectorWeight_mem a (cubicBodyVector q x)).1
  rw [cubicSignedPoint,abs_mul,abs_of_nonneg (mul_nonneg hfin ENNReal.toReal_nonneg)]
  refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (mul_nonneg hfin ENNReal.toReal_nonneg)
    hgate)).trans ?_
  rw [ENNReal.ofReal_mul hfin]
  exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le

include hInv hZ hU in
theorem cubicShellSigned_nonsection (g : CubicArchGroup K) :
    ∃ w : TernaryCubic K → ℝ≥0∞,
      (∀ f, w f ≠ 0 → w f ≤ 1 ∧ BetaIntegral (cubicAdelicNormalizedBeta q) f ∧
        ternaryCubicDiscriminant f.coordinates ≠ 0 ∧ ¬f.SectionEquivalent ∧
        cubicBodyArchWeight a Z d g f ≠ 0) ∧
      ENNReal.ofReal |cubicShellSigned a Z d T U q g| ≤ cubicSectionMass a q d Z g + ∑' f, w f := by
  let w := fun f : TernaryCubic K =>
    if BetaIntegral (cubicAdelicNormalizedBeta q) f ∧ ¬f.SectionEquivalent ∧
      cubicBodyArchWeight a Z d g f ≠ 0 then (1:ℝ≥0∞) else 0
  refine ⟨w,?_,?_⟩
  · intro f hf
    unfold w at hf
    split at hf
    · rename_i h
      exact ⟨(ite_eq_left h).le,h.1,(cubicBodyArchWeight_support a Z d g f h.2.2).choose,h.2⟩
    · contradiction
  let v := fun x : CubicBodyPoint q => if x.val.SectionEquivalent then
    ENNReal.ofReal (cubicFullVectorWeight a (cubicBodyVector q x)) * cubicBodyArchWeight a Z d g x.val else 0
  have hp (x : CubicBodyPoint q) :
      cubicBodyTerm a Z d q g T U x + cubicBodyTerm a Z d q g T (-U) x ≤ v x + w x.val := by
    have hg : |cubicBodyGate T U x.val| ≤ 1 := by
      unfold cubicBodyGate
      split_ifs <;> simp [hU]
    have he : cubicBodyGate T (-U) x.val = -cubicBodyGate T U x.val := by
      unfold cubicBodyGate
      split_ifs <;> simp
    have hab : ∀ z : ℝ, ENNReal.ofReal z + ENNReal.ofReal (-z) = ENNReal.ofReal |z| := by
      intro z
      rcases le_total 0 z with hz|hz
      · rw [abs_of_nonneg hz,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hz),add_zero]
      · rw [abs_of_nonpos hz,ENNReal.ofReal_of_nonpos hz,zero_add]
    rw [cubicBodyTerm,cubicBodyTerm,he,←add_mul,hab]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hg) le_rfl).trans ?_
    rw [ENNReal.ofReal_one,one_mul]
    by_cases h : x.val.SectionEquivalent
    · exact (ite_eq_left h).ge.trans (le_add_right le_rfl)
    by_cases hr : cubicBodyArchWeight a Z d g x.val = 0
    · rw [hr,mul_zero]
      exact zero_le
    have hw : w x.val = 1 := ite_eq_left ⟨x.property,h,hr⟩
    rw [hw]
    obtain ⟨hn,hp,_⟩ := cubicBodyArchWeight_support a Z d g x.val hr
    let s := cubicShellSection (archPairOf (cubicNormalizedPair x.val hn)) (cubicShellScale K Z)
    obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
    obtain ⟨b,hb⟩ := cubicShellSection_equivalent v₀ (hInv v₀) x.val hn _ (cubicShellScale_pos (K:=K) Z hZ)
    let : Finite (MulAction.stabilizer (CubicArchGroup K) s) :=
      ((cubicTail_stabilizer_bound (K:=K) hInv).choose_spec x.val hn s b hb).1
    rw [cubicBodyArchWeight,dite_eq_left hn,ite_eq_left hp]
    have hfin := ENNReal.ofReal_le_ofReal (cubicFullVectorWeight_mem a (cubicBodyVector q x)).2
    rw [ENNReal.ofReal_one] at hfin
    exact (mul_le_mul' hfin (cubicArchWindowWeight_le_one s _ g _)).trans (by simp)
  have habs (x y : ℝ≥0∞) : ENNReal.ofReal |x.toReal-y.toReal| ≤ x+y := by
    refine (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans ?_
    rw [abs_of_nonneg ENNReal.toReal_nonneg,abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    exact add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le
  refine (habs _ _).trans ?_
  rw [cubicBodyTally,cubicBodyTally,←ENNReal.tsum_add]
  refine (ENNReal.tsum_le_tsum hp).trans ?_
  rw [ENNReal.tsum_add]
  apply add_le_add le_rfl
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [←Finset.sum_image (f:=w) Subtype.val_injective.injOn]
  exact ENNReal.sum_le_tsum _

include hInv in
theorem cubicShellSigned_cusp (β : BetaDomain (cubicAdelicNormalizedBeta q))
    (hdet : ∀ v : InfinitePlace K, ∀ M : Mat3 v.Completion, cubicWindowBox d M → M.det ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z > (0:ℝ), ∀ (T : Finset (Pair K)) (U : Pair K → ℝ),
      (∀ p, |U p| ≤ 1) → ∀ L > (0:ℝ),
      let G := β.F \ β.body L
      (∫⁻ g in G, ENNReal.ofReal |cubicShellSigned a Z d T U q g| ∂cubicArchHaarMeasure K) ≤
        (∫⁻ g in G, cubicSectionMass a q d Z g ∂cubicArchHaarMeasure K) +
          ENNReal.ofReal (C*Z^(5/6:ℝ)*L⁻¹) := by
  obtain ⟨H,hH,hbox⟩ := cubicShellSection_box a
  obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
  obtain ⟨C,hC,h⟩ := β.tail_weighted v₀ (hInv v₀) (cubicSmallWindow K d)
    (cubicSmallWindow_compact d hdet) H hH
  refine ⟨C,hC,?_⟩
  intro Z hZ T U hU L hL G
  choose w hw hbound using fun g => cubicShellSigned_nonsection a Z d q hInv hZ T U hU g
  refine (lintegral_mono hbound).trans ?_
  rw [lintegral_add_left (cubicSectionMass_measurable a Z d hInv hZ hdet q)]
  refine add_le_add le_rfl (h Z L hZ hL w ?_)
  intro g _ f hf
  obtain ⟨hle,hi,hD,hn,ha⟩ := hw g f hf
  obtain ⟨hd,hp,b,hb,he⟩ := cubicBodyArchWeight_support a Z d g f ha
  exact ⟨hle,⟨b,hb,_,hbox Z hZ _ hp,he⟩,hi,hD,hn⟩

end SelmerRank.CubicPoint
