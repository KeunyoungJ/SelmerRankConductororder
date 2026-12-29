import SelmerRank.CubicSignedSupport

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open QuarticPoint CubicArchVolume CubicSiegel HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {P D : Type}
variable (a : IntegralContent K) (S : Finset (FinitePrime K)) (k : ℕ)
    (Ω : (P × ArchPair K) × D → Prop) (u : CubicBodyLabels K k → ℝ)
    (t : CubicBodyLabels K k → P) (q : CubicAdelicClass K)
    (d Z : ℝ) (g : CubicArchGroup K)

def cubicShellCutValue (p : ArchPair K) (y : AdelicVectors K 10) : ℝ :=
  let l := bodyFullLabel S k y
  if ∃ z, Ω ((t l,p),z) then u l else 0

theorem cubicShellCutValue_abs (hu : ∀ l, |u l| ≤ 1) (p : ArchPair K) (y : AdelicVectors K 10) :
    |cubicShellCutValue S k Ω u t p y| ≤ 1 := by
  unfold cubicShellCutValue
  dsimp only
  split
  · exact hu _
  · simp

theorem cubicShellWindow_rational (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hZ : 0 < Z) (f : TernaryCubic K) (hf : ternaryCubicDiscriminant f.coordinates ≠ 0) (x : P) :
    (∃ z, cubicShellWindowGraph Ω d ((cubicShellParams a Z g x,cubicMixedCoeffs f),z)) ↔
      let p := archPairOf (cubicNormalizedPair f hf)
      quarticShellSlice a Z p ∧ (∃ z, Ω ((x,p),z)) ∧ ∃ w ∈ cubicSmallWindow K d,
        archEmbed f = g • (w • cubicShellSection p (cubicShellScale K Z)) := by
  change cubicMixedCoeffs f ∈ {y | ∃ z, cubicShellWindowGraph Ω d ((cubicShellParams a Z g x,y),z)} ↔ _
  rw [←cubicShellWindow_eq]
  constructor
  · intro h
    obtain ⟨_,hp⟩ := cubicShellWindow_support hInv a Ω d Z hZ g x f h
    exact hp
  · rintro ⟨hp,hcut,w,hw,he⟩
    exact ⟨_,hp,hcut,w,hw,by rw [cubicMixedArch_rational]; exact he⟩

theorem cubicShellFullPoint_eq (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hZ : 0 < Z) (hi : ∀ p, quarticShellSlice a Z p →
      Set.InjOn (fun w : CubicArchGroup K => w • cubicShellSection p (cubicShellScale K Z))
        (cubicSmallWindow K d))
    (x : CubicBodyPoint q) (hf : ternaryCubicDiscriminant x.val.coordinates ≠ 0) :
    let y := cubicBodyVector q x
    let p := archPairOf (cubicNormalizedPair x.val hf)
    (3:ℝ)⁻¹ ^ Module.finrank ℚ K *
      cubicBodyFull a S k (cubicShellWindowGraph Ω d) u
        (fun l => cubicShellParams a Z g (t l)) q x =
      cubicShellCutValue S k Ω u t p y *
        (cubicFullVectorWeight a y * (cubicBodyArchWeight a Z d g x.val).toReal) := by
  let p := archPairOf (cubicNormalizedPair x.val hf)
  let y := cubicBodyVector q x
  let l := bodyFullLabel S k y
  have he := cubicShellWindow_rational a Ω d Z g hInv hZ x.val hf (t l)
  dsimp only
  unfold cubicBodyFull cubicBodyAux cubicShellCutValue
  dsimp only
  change (3:ℝ)⁻¹ ^ Module.finrank ℚ K * (cubicFullVectorWeight a y *
    (if ∃ z, cubicShellWindowGraph Ω d ((cubicShellParams a Z g (t l),cubicMixedCoeffs x.val),z)
      then u l else 0)) = (if ∃ z, Ω ((t l,p),z) then u l else 0) *
        (cubicFullVectorWeight a y * (cubicBodyArchWeight a Z d g x.val).toReal)
  rw [he]
  by_cases hp : quarticShellSlice a Z (archPairOf (cubicNormalizedPair x.val hf))
  · rw [cubicBodyArchWeight_eq a Z d hZ g hi x.val hf hp]
    dsimp only [p]
    rw [and_iff_right hp]
    by_cases hcut : ∃ z, Ω ((t l,archPairOf (cubicNormalizedPair x.val hf)),z)
    · rw [and_iff_right hcut,ite_eq_left hcut]
      split
      · rw [ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_ofNat,inv_pow]
        ring
      · simp
    · simp [hcut]
  · rw [cubicBodyArchWeight,dite_eq_left hf,ite_eq_right hp]
    simp [hp]

variable (T : Finset (Pair K)) (U : Pair K → ℝ)

def cubicShellTestMatches : Prop :=
  ∀ (x : CubicBodyPoint q) (hf : ternaryCubicDiscriminant x.val.coordinates ≠ 0),
    quarticShellSlice a Z (archPairOf (cubicNormalizedPair x.val hf)) →
    cubicFullVectorWeight a (cubicBodyVector q x) ≠ 0 →
    ¬x.val.SectionEquivalent →
    cubicShellCutValue S k Ω u t (archPairOf (cubicNormalizedPair x.val hf)) (cubicBodyVector q x) =
      cubicBodyGate T U x.val

def cubicSectionMass (g : CubicArchGroup K) : ℝ≥0∞ :=
  ∑' x : CubicBodyPoint q, if x.val.SectionEquivalent then
    ENNReal.ofReal (cubicFullVectorWeight a (cubicBodyVector q x)) *
      cubicBodyArchWeight a Z d g x.val else 0

theorem cubicShellFullSum_comparison (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hZ : 0 < Z) (hi : ∀ p, quarticShellSlice a Z p →
      Set.InjOn (fun w : CubicArchGroup K => w • cubicShellSection p (cubicShellScale K Z))
        (cubicSmallWindow K d))
    (hu : ∀ l, |u l| ≤ 1) (hU : ∀ p, |U p| ≤ 1)
    (hm : cubicShellTestMatches a S k Ω u t q Z T U)
    (A : Finset (CubicBodyPoint q)) (hA : ∀ x ∈ A, ternaryCubicDiscriminant x.val.coordinates ≠ 0)
    (hsupp : ∀ x : CubicBodyPoint q, cubicBodyArchWeight a Z d g x.val ≠ 0 → x ∈ A) :
    ENNReal.ofReal |cubicShellSigned a Z d T U q g -
      (3:ℝ)⁻¹ ^ Module.finrank ℚ K * cubicShellFullSum a S k Ω u t q d Z g A| ≤
      2 * cubicSectionMass a q d Z g := by
  let W := fun x : CubicBodyPoint q => if x.val.SectionEquivalent then
    ENNReal.ofReal (cubicFullVectorWeight a (cubicBodyVector q x)) *
      cubicBodyArchWeight a Z d g x.val else 0
  rw [cubicShellSigned_eq_sum a Z d hInv hZ T U q g A hsupp,cubicShellFullSum,
    Finset.mul_sum,←Finset.sum_sub_distrib]
  refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  refine (Finset.sum_le_sum (g:=fun x => 2*W x) ?_).trans ?_
  · intro x hx
    let y := cubicBodyVector q x
    let p := archPairOf (cubicNormalizedPair x.val (hA x hx))
    let r := cubicBodyArchWeight a Z d g x.val
    rw [cubicShellFullPoint_eq a S k Ω u t q d Z g hInv hZ hi x (hA x hx),cubicSignedPoint,←sub_mul]
    by_cases he : x.val.SectionEquivalent
    · have hg : |cubicBodyGate T U x.val| ≤ 1 := by
        rw [cubicBodyGate,dite_eq_left (hA x hx)]
        split
        · exact hU _
        · simp
      have hcut := cubicShellCutValue_abs S k Ω u t hu p y
      have hw : 0 ≤ cubicFullVectorWeight a y := (cubicFullVectorWeight_mem a y).1
      have hr : 0 ≤ r.toReal := ENNReal.toReal_nonneg
      have hb : |cubicBodyGate T U x.val - cubicShellCutValue S k Ω u t p y| ≤ 2 :=
        (abs_sub _ _).trans (by linarith)
      rw [abs_mul,abs_of_nonneg (mul_nonneg hw hr)]
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb (mul_nonneg hw hr))).trans ?_
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
        ENNReal.ofReal_mul hw,show W x = _ from ite_eq_left he]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl ENNReal.ofReal_toReal_le)
    · by_cases hw : cubicFullVectorWeight a y = 0
      · simp [y] at hw
        simp [hw]
      by_cases hr : r = 0
      · simp [r] at hr
        simp [hr]
      obtain ⟨_,hp,_⟩ := cubicBodyArchWeight_support a Z d g x.val hr
      rw [hm x (hA x hx) hp hw he,sub_self,zero_mul,abs_zero,ENNReal.ofReal_zero]
      exact zero_le
  · rw [←Finset.mul_sum]
    exact mul_le_mul' le_rfl (ENNReal.sum_le_tsum A)

end SelmerRank.CubicPoint
