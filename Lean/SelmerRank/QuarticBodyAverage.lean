import SelmerRank.QuarticBodyComparison

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


variable (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z) (q : QuarticAdelicClass K)

theorem quarticBodyArchWeight_measurable (f : BinaryQuartic K) :
    Measurable (fun g => ENNReal.ofReal (quarticBodyArchWeight a Z hZ g f)) := by
  by_cases h : ∃ g, quarticBodyArchWeight a Z hZ g f ≠ 0
  · obtain ⟨g,h⟩ := h
    obtain ⟨σ,b,hl⟩ := quarticBodyArchWeight_ne_zero h
    obtain ⟨hp,hw⟩ := (quarticBodyLabel_iff ..).mp hl
    let p := quarticBodyPair f
    let : ∀ v, (archPairCurve p v).IsElliptic := archPairCurve_elliptic p (fun v => (hp.1.1 v).2.2)
    obtain ⟨c,_,_,u,_,he⟩ := hw
    let s := archQuarticScale K Z
    let hs := archQuarticScale_pos K hZ
    let r := uniformArchTuple (archPairCurve p) s hs c
    have hf : (g*u) • r = quarticArchEmbedding f := by
      rw [mul_smul,show u • r = g⁻¹ • quarticArchEmbedding f from he,smul_inv_smul]
    simp_rw [fun w => quarticBodyArchWeight_eq a Z hZ w f p hp c (g*u) hf]
    rw [←hf]
    exact quarticArchWindowWeight_measurable r
      (uniformArchTuple_nonsingular (archPairCurve p) s hs c) _ _
      quarticArchSmallWindow_compact.measurableSet
  · push Not at h
    simp_rw [h]
    exact measurable_const

theorem quarticBodyExceptionMass_measurable :
    Measurable (fun g => ENNReal.ofReal (quarticBodyExceptionMass a Z hZ q g)) := by
  let : Countable (BinaryQuartic K) := quartic_countable
  let w := fun x : QuarticBodyPoint q =>
    if quarticBodyExceptional x.val then ENNReal.ofReal (quarticFullVectorWeight a (quarticBodyVector q x)) else 0
  have he (g : QuarticArchGroup K) :
      ENNReal.ofReal (quarticBodyExceptionMass a Z hZ q g) =
        ∑' x : QuarticBodyPoint q, ENNReal.ofReal (quarticBodyArchWeight a Z hZ g x.val) * w x := by
    rw [quarticBodyExceptionMass,ENNReal.ofReal_sum_of_nonneg
      (fun x hx => mul_nonneg (quarticBodyArchWeight_mem a Z hZ g x.val).1
        (quarticBodyVector_weight_mem q x a
          (quarticBodyPoints_regular a Z hZ q g x (Finset.mem_filter.mp hx).1)).1)]
    symm
    rw [tsum_eq_sum (s:=(quarticBodyPoints a Z hZ q g).filter
      (fun x => quarticBodyExceptional x.val))]
    · apply Finset.sum_congr rfl
      intro x hx
      rw [show w x = _ from ite_eq_left (Finset.mem_filter.mp hx).2,
        ENNReal.ofReal_mul (quarticBodyArchWeight_mem a Z hZ g x.val).1]
    · intro x hn
      by_cases hx : quarticBodyExceptional x.val
      · have hz : quarticBodyArchWeight a Z hZ g x.val = 0 :=
          by_contra fun h => hn (Finset.mem_filter.mpr
            ⟨(quarticBodyPoints_mem ..).mpr (quarticBodyArchWeight_ne_zero h),hx⟩)
        rw [hz,ENNReal.ofReal_zero,zero_mul]
      · simp [w,hx]
  simp_rw [he]
  exact Measurable.tsum fun x => (quarticBodyArchWeight_measurable a Z hZ x.val).mul_const (w x)

variable {P D : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
  [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]

theorem quarticBodySigned_average (hC : LocalConductorInput K) (X : ℝ) (U : IsoClass K → ℝ)
    (c : ℕ) (Ω : (P × ArchPair K) × D → Prop) (hBW : BarroeroWidmerProjectionInput)
    (hc : quarticBodyPrecision a ≤ c) (hΩ : RealExpRegion _ Ω) (B δ : ℝ)
    (hd : 0 < δ) (hsmall : δ*(2*c*5+3:ℕ) < quarticLatticeSaving K/2)
    (primes : QuarticRecordPrimeSet a := quarticDefaultRecordPrimeSet a) :
    let S := primes.val
    let μ := quarticArchHaarMeasure K
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : QuarticAdelicClass K) (Z : ℝ) (hZ : 1 ≤ Z)
      (G : Set (QuarticArchGroup K)), NullMeasurableSet G μ →
      (∀ g ∈ G, ∃ ρ, 0 ≤ ρ ∧ 5*ρ ≤ quarticLatticeSaving K ∧ quarticArchGrowth g B Z ρ) →
      ∀ (u : QuarticBodyLabels K c → ℝ) (t : QuarticBodyLabels K c → P), (∀ l, |u l| ≤ 1) →
      (∀ g ∈ G, quarticBodyTestMatches a c Ω u t hC X U Z (zero_lt_one.trans_le hZ) q g primes) →
      (∫⁻ g in G, ENNReal.ofReal |quarticBodySigned hC X a Z (zero_lt_one.trans_le hZ) U q g -
        quarticBodyCylinderMain a S c Ω u t (Z^δ) Z (zero_lt_one.trans_le hZ) q g| ∂μ) ≤
          (∫⁻ g in G, ENNReal.ofReal (quarticBodyExceptionMass a Z (zero_lt_one.trans_le hZ) q g) ∂μ) +
            (∫⁻ g in G, ∑ x ∈ quarticBodyPoints a Z (zero_lt_one.trans_le hZ) q g,
              quarticBodyPointError a c Ω u t (Z^δ) q x primes ∂μ) +
            ENNReal.ofReal (C*Z^(5/6-quarticLatticeSaving K/2))*μ G := by
  intro S μ
  obtain ⟨C,hC',h⟩ := quarticBodySigned_comparison a c Ω hC X U hBW hc hΩ B δ hd hsmall primes
  refine ⟨C,hC',?_⟩
  intro q Z hZ G hG hg u t hu hm
  rw [←lintegral_add_left (quarticBodyExceptionMass_measurable a Z (zero_lt_one.trans_le hZ) q),
    ←setLIntegral_const,←lintegral_add_right _ measurable_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem₀ hG] with g hmem
  obtain ⟨ρ,hρ,hs,hb⟩ := hg g hmem
  exact h q Z hZ g ρ hρ hs hb u t hu (hm g hmem)

end SelmerRank.QuarticPoint
