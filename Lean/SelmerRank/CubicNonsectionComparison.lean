import SelmerRank.CubicNonsection
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open QuarticPoint CubicArchVolume CubicSiegel HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {P D : Type}
variable (a : IntegralContent K) (Z d : ℝ)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (hZ : 0 < Z)
    (T : Finset (Pair K)) (U : Pair K → ℝ) (q : CubicAdelicClass K)
    (g : CubicArchGroup K)

include hInv hZ in
theorem cubicNonsectionSigned_eq_sum (A : Finset (CubicBodyPoint q))
    (hA : ∀ x : CubicBodyPoint q, cubicBodyArchWeight a Z d g x.val ≠ 0 → x ∈ A) :
    cubicNonsectionSigned a Z d q T U g = ∑ x ∈ A, if x.val.SectionEquivalent then 0 else cubicSignedPoint a Z d T U q g x := by
  have he (V : Pair K → ℝ) :
      (cubicNonsectionTally a Z d q g T V).toReal =
        ∑ x ∈ A, (if x.val.SectionEquivalent then 0 else cubicBodyTerm a Z d q g T V x).toReal := by
    rw [cubicNonsectionTally,tsum_eq_sum (s:=A)]
    · apply ENNReal.toReal_sum
      intro x _
      by_cases he : x.val.SectionEquivalent
      · simp [he]
      rw [ite_eq_right he]
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      by_cases hw : cubicBodyArchWeight a Z d g x.val = 0
      · rw [hw]
        exact ENNReal.zero_ne_top
      obtain ⟨hd,hp,_⟩ := cubicBodyArchWeight_support a Z d g x.val hw
      rw [cubicBodyArchWeight,dite_eq_left hd,ite_eq_left hp]
      let r := cubicShellSection (archPairOf (cubicNormalizedPair x.val hd)) (cubicShellScale K Z)
      obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
      obtain ⟨b,hb⟩ := cubicShellSection_equivalent v₀ (hInv v₀) x.val hd _ (cubicShellScale_pos (K:=K) Z hZ)
      let : Finite (MulAction.stabilizer (CubicArchGroup K) r) :=
        ((cubicTail_stabilizer_bound (K:=K) hInv).choose_spec _ hd r b hb).1
      exact (cubicArchWindowWeight_le_one r _ g _).trans_lt ENNReal.one_lt_top |>.ne
    · intro x hx
      by_cases he : x.val.SectionEquivalent
      · simp [he]
      rw [ite_eq_right he,cubicBodyTerm,show cubicBodyArchWeight a Z d g x.val = 0 from
        by_contra fun h => hx (hA x h),mul_zero,mul_zero]
  rw [cubicNonsectionSigned,he,he,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split
  · simp
  · exact cubicBodyTerm_real a Z d T U q g x

variable (a : IntegralContent K) (S : Finset (FinitePrime K)) (k : ℕ)
    (Ω : (P × ArchPair K) × D → Prop) (u : CubicBodyLabels K k → ℝ)
    (t : CubicBodyLabels K k → P) (q : CubicAdelicClass K)
    (d Z : ℝ) (g : CubicArchGroup K)

variable (T : Finset (Pair K)) (U : Pair K → ℝ)

theorem cubicNonsectionFullSum_comparison (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hZ : 0 < Z) (hi : ∀ p, quarticShellSlice a Z p →
      Set.InjOn (fun w : CubicArchGroup K => w • cubicShellSection p (cubicShellScale K Z))
        (cubicSmallWindow K d))
    (hu : ∀ l, |u l| ≤ 1)
    (hm : cubicShellTestMatches a S k Ω u t q Z T U)
    (A : Finset (CubicBodyPoint q)) (hA : ∀ x ∈ A, ternaryCubicDiscriminant x.val.coordinates ≠ 0)
    (hsupp : ∀ x : CubicBodyPoint q, cubicBodyArchWeight a Z d g x.val ≠ 0 → x ∈ A) :
    ENNReal.ofReal |cubicNonsectionSigned a Z d q T U g -
      (3:ℝ)⁻¹ ^ Module.finrank ℚ K * cubicShellFullSum a S k Ω u t q d Z g A| ≤
      cubicSectionMass a q d Z g := by
  let W := fun x : CubicBodyPoint q => if x.val.SectionEquivalent then
    ENNReal.ofReal (cubicFullVectorWeight a (cubicBodyVector q x)) *
      cubicBodyArchWeight a Z d g x.val else 0
  rw [cubicNonsectionSigned_eq_sum a Z d hInv hZ T U q g A hsupp,cubicShellFullSum,
    Finset.mul_sum,←Finset.sum_sub_distrib]
  refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  refine (Finset.sum_le_sum (g:=fun x => W x) ?_).trans ?_
  · intro x hx
    let y := cubicBodyVector q x
    let p := archPairOf (cubicNormalizedPair x.val (hA x hx))
    let r := cubicBodyArchWeight a Z d g x.val
    rw [cubicShellFullPoint_eq a S k Ω u t q d Z g hInv hZ hi x (hA x hx)]
    by_cases he : x.val.SectionEquivalent
    · rw [ite_eq_left he,zero_sub,abs_neg,abs_mul]
      have hcut := cubicShellCutValue_abs S k Ω u t hu p y
      have hw : 0 ≤ cubicFullVectorWeight a y := (cubicFullVectorWeight_mem a y).1
      have hr : 0 ≤ r.toReal := ENNReal.toReal_nonneg
      rw [abs_of_nonneg (mul_nonneg hw hr)]
      refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (mul_nonneg hw hr) hcut)).trans ?_
      rw [ENNReal.ofReal_mul hw,show W x = _ from ite_eq_left he]
      exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le
    · rw [ite_eq_right he,cubicSignedPoint,←sub_mul]
      by_cases hw : cubicFullVectorWeight a y = 0
      · simp [y] at hw
        simp [hw]
      by_cases hr : r = 0
      · simp [r] at hr
        simp [hr]
      obtain ⟨_,hp,_⟩ := cubicBodyArchWeight_support a Z d g x.val hr
      rw [hm x (hA x hx) hp hw he,sub_self,zero_mul,abs_zero,ENNReal.ofReal_zero]
      exact zero_le
  · exact ENNReal.sum_le_tsum A

end SelmerRank.CubicPoint
