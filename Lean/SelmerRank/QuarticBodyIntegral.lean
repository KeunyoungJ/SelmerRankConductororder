import SelmerRank.QuarticBodyTally

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


variable (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z)
  (F : QuarticAdelicClass K → Set (QuarticArchGroup K))

def quarticBodyPairTally (p : Pair K) (q : QuarticAdelicClass K) (g : QuarticArchGroup K) : ℝ≥0∞ :=
  ∑' o : SolubleOrbits p, quarticBodyOrbitTally a Z hZ q g o

theorem quarticBodyPairTally_measurable (p : Pair K) [Finite (SolubleOrbits p)]
    (hp : quarticShellSlice a Z (archPairOf p)) (q : QuarticAdelicClass K) :
    Measurable (quarticBodyPairTally a Z hZ p q) :=
  Measurable.tsum fun o => quarticBodyOrbitTally_measurable a Z hZ q p hp o

def quarticBodyAverage (T : Finset (Pair K)) (U : Pair K → ℝ) : ℝ≥0∞ :=
  (quarticArchHaarMeasure K (quarticArchSmallWindow K))⁻¹ *
    ∑' q : QuarticAdelicClass K, ∫⁻ g in F q, quarticBodyTally a Z hZ q g T U ∂quarticArchHaarMeasure K

variable (hF : ∀ q, IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K))
include hF

theorem arithmeticOrbitCount_body (p : Pair K) [Finite (SolubleOrbits p)]
    (ha : contentIdeal p = (a.val : NFFractionalIdeal K)) (hp : quarticShellSlice a Z (archPairOf p)) :
    ENNReal.ofReal (arithmeticOrbitCount p) =
      (quarticArchHaarMeasure K (quarticArchSmallWindow K))⁻¹ *
        ∑' q : QuarticAdelicClass K,
          ∫⁻ g in F q, quarticBodyPairTally a Z hZ p q g ∂quarticArchHaarMeasure K := by
  let : ∀ v, (archPairCurve (archPairOf p) v).IsElliptic :=
    archPairCurve_elliptic _ (fun v => (hp.1.1 v).2.2)
  choose c u hu using quarticBodyOrbit_section p _ (archQuarticScale_pos K hZ)
  let r := fun o => uniformArchTuple (archPairCurve (archPairOf p)) (archQuarticScale K Z)
    (archQuarticScale_pos K hZ) (c o)
  rw [arithmeticOrbitCount_arch p a ha r (fun o => uniformArchTuple_nonsingular _ _ _ (c o))
    u hu F _ hF quarticArchSmallWindow_compact.measurableSet quarticArchSmallWindow_inv
      quarticArchSmallWindow_haar.1 quarticArchSmallWindow_haar.2]
  congr 1
  unfold quarticRationalArchWeightedIntegral
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro q
  unfold quarticBodyPairTally
  rw [lintegral_tsum (fun o => (quarticBodyOrbitTally_measurable a Z hZ q p hp o).aemeasurable)]
  apply tsum_congr
  intro o
  simp_rw [quarticBodyOrbitTally_eq a Z hZ q p hp o (c o) (u o) (hu o)]
  rfl

theorem quarticBodyAverage_eq (T : Finset (Pair K)) (U : Pair K → ℝ)
    (hf : ∀ p ∈ T, Finite (SolubleOrbits p))
    (ht : ∀ p ∈ T, contentIdeal p = (a.val : NFFractionalIdeal K) ∧
      quarticShellSlice a Z (archPairOf p)) :
    quarticBodyAverage a Z hZ F T U =
      ∑' p : T, ENNReal.ofReal (U p.val) * ENNReal.ofReal (arithmeticOrbitCount p.val) := by
  let : ∀ p : T, Finite (SolubleOrbits p.val) := fun p => hf p.val p.property
  have e (q : QuarticAdelicClass K) :
      (∫⁻ g in F q, quarticBodyTally a Z hZ q g T U ∂quarticArchHaarMeasure K) =
      ∑' p : T, ENNReal.ofReal (U p.val) *
        (∫⁻ g in F q, quarticBodyPairTally a Z hZ p.val q g ∂quarticArchHaarMeasure K) := by
    simp_rw [quarticBodyTally_eq]
    have hh (p : T) := quarticBodyPairTally_measurable a Z hZ p.val (ht p.val p.property).2 q
    refine (lintegral_tsum (μ:=(quarticArchHaarMeasure K).restrict (F q))
      (fun p : T => ((hh p).const_mul (ENNReal.ofReal (U p.val))).aemeasurable)).trans ?_
    exact tsum_congr fun p => lintegral_const_mul _ (hh p)
  unfold quarticBodyAverage
  simp_rw [e]
  rw [ENNReal.tsum_comm,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  rw [arithmeticOrbitCount_body a Z hZ F hF p.val (ht p.val p.property).1 (ht p.val p.property).2,
    ENNReal.tsum_mul_left,mul_left_comm]

end SelmerRank.QuarticPoint
