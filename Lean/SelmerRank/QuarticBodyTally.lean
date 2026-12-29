import SelmerRank.QuarticBodyOrbit

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


def quarticBodyGate (T : Finset (Pair K)) (U : Pair K → ℝ) (f : BinaryQuartic K) : ℝ :=
  if hn : f.nonsingular then
    if quarticNormalizedPair f hn ∈ T ∧ ¬ f.projectiveRoots.Nonempty then U (quarticNormalizedPair f hn) else 0
  else 0

variable (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z) (q : QuarticAdelicClass K)

/-- Positive-part tally of the actual integral coefficients. There is no
rational or local orbit label in the summation index. -/
def quarticBodyTerm (g : QuarticArchGroup K) (T : Finset (Pair K)) (U : Pair K → ℝ)
    (x : QuarticBodyPoint q) : ℝ≥0∞ :=
  ENNReal.ofReal (quarticBodyGate T U x.val) *
    (ENNReal.ofReal (quarticFullVectorWeight a (quarticBodyVector q x)) *
      ENNReal.ofReal (quarticBodyArchWeight a Z hZ g x.val))

def quarticBodyTally (g : QuarticArchGroup K) (T : Finset (Pair K)) (U : Pair K → ℝ) : ℝ≥0∞ :=
  ∑' x : QuarticBodyPoint q, quarticBodyTerm a Z hZ q g T U x

def quarticBodyOrbitTally (g : QuarticArchGroup K) {p : Pair K} (o : SolubleOrbits p) : ℝ≥0∞ :=
  ∑' x : QuarticBetaIntegralPoint q o.out.val.val,
    ENNReal.ofReal (quarticAdelicPlaceWeight a (quarticAdelicNormalizedBeta q • quarticAdelicModel x.val)) *
      ENNReal.ofReal (quarticBodyArchWeight a Z hZ g x.val)

theorem quarticBodyTerm_support (g : QuarticArchGroup K) (T : Finset (Pair K)) (U : Pair K → ℝ) :
    Function.support (quarticBodyTerm a Z hZ q g T U) ⊆ Set.range (quarticBodyPointOf T q) := by
  intro x hx
  change quarticBodyTerm a Z hZ q g T U x ≠ 0 at hx
  unfold quarticBodyTerm at hx
  have harch : quarticBodyArchWeight a Z hZ g x.val ≠ 0 :=
    fun he => hx (by rw [he,ENNReal.ofReal_zero,mul_zero,mul_zero])
  have hfin : quarticFullVectorWeight a (quarticBodyVector q x) ≠ 0 :=
    fun he => hx (by rw [he,ENNReal.ofReal_zero,zero_mul,mul_zero])
  obtain ⟨_,hn,hinf⟩ := quarticBodyArchWeight_support harch
  have hs := (quarticBodyVector_weight_ne_zero q x a hn hfin).2
  rw [quarticBodyGate,dite_eq_left hn] at hx
  split at hx
  · rename_i h
    exact quarticBodyPointOf_range T q x hn h.1 ⟨⟨hs,hinf⟩,h.2⟩
  · simp at hx

theorem quarticBodyTally_eq (g : QuarticArchGroup K) (T : Finset (Pair K)) (U : Pair K → ℝ) :
    quarticBodyTally a Z hZ q g T U =
      ∑' p : T, ENNReal.ofReal (U p.val) *
        ∑' o : SolubleOrbits p.val, quarticBodyOrbitTally a Z hZ q g o := by
  rw [quarticBodyTally,←(quarticBodyPointOf_injective T q).tsum_eq
    (quarticBodyTerm_support a Z hZ q g T U)]
  rw [ENNReal.tsum_sigma (fun p i => quarticBodyTerm a Z hZ q g T U (quarticBodyPointOf T q ⟨p,i⟩))]
  apply tsum_congr
  intro p
  rw [ENNReal.tsum_sigma (fun o x => quarticBodyTerm a Z hZ q g T U (quarticBodyPointOf T q ⟨p,o,x⟩)),
    ←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro o
  rw [quarticBodyOrbitTally,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  obtain ⟨hf,hr⟩ := quarticBodyOrbit_invariants o x.val x.property.1
  have hn := hf.2.2
  have hp := quarticBodyOrbit_pair o x.val x.property.1 hn
  have he : quarticBodyGate T U x.val = U p.val := by
    rw [quarticBodyGate,dite_eq_left hn,hp,ite_eq_left ⟨p.property,hr⟩]
  rw [quarticBodyTerm,quarticBodyVector_weight]
  exact congrArg (fun z => ENNReal.ofReal z *
    (ENNReal.ofReal (quarticAdelicPlaceWeight a (quarticAdelicNormalizedBeta q • quarticAdelicModel x.val)) *
      ENNReal.ofReal (quarticBodyArchWeight a Z hZ g x.val))) he

theorem quarticBodyOrbitTally_eq (p : Pair K) (hp : quarticShellSlice a Z (archPairOf p))
    [∀ v, (archPairCurve (archPairOf p) v).IsElliptic] (o : SolubleOrbits p)
    (c : ArchSectionIndex (archSignVector (archPairCurve (archPairOf p)))) (u : QuarticArchGroup K)
    (hu : u • uniformArchTuple (archPairCurve (archPairOf p)) (archQuarticScale K Z)
      (archQuarticScale_pos K hZ) c = quarticArchEmbedding o.out.val.val) (g : QuarticArchGroup K) :
    quarticBodyOrbitTally a Z hZ q g o =
      ∑' x : QuarticBetaIntegralPoint q o.out.val.val,
        ENNReal.ofReal (quarticAdelicPlaceWeight a (quarticAdelicNormalizedBeta q • quarticAdelicModel x.val)) *
        quarticArchWindowWeight (uniformArchTuple (archPairCurve (archPairOf p)) (archQuarticScale K Z)
          (archQuarticScale_pos K hZ) c) (quarticArchEmbedding x.val) g (quarticArchSmallWindow K) := by
  apply tsum_congr
  intro x
  obtain ⟨b,hb⟩ := MulAction.mem_orbit_iff.mp x.property.1
  refine congrArg (_ * ·) (quarticBodyArchWeight_eq a Z hZ g x.val _ hp c (quarticRationalArchMap b * u) ?_)
  rw [mul_smul,hu,←quarticRationalArchMap_smul,hb]

theorem quarticBodyOrbitTally_measurable (p : Pair K) (hp : quarticShellSlice a Z (archPairOf p))
    (o : SolubleOrbits p) :
    Measurable (fun g => quarticBodyOrbitTally a Z hZ q g o) := by
  let : ∀ v, (archPairCurve (archPairOf p) v).IsElliptic :=
    archPairCurve_elliptic _ (fun v => (hp.1.1 v).2.2)
  let : Countable (BinaryQuartic K) := quartic_countable
  obtain ⟨c,u,hu⟩ := quarticBodyOrbit_section p _ (archQuarticScale_pos K hZ) o
  let r := uniformArchTuple (archPairCurve (archPairOf p)) (archQuarticScale K Z)
    (archQuarticScale_pos K hZ) c
  simp_rw [quarticBodyOrbitTally_eq a Z hZ q p hp o c u hu]
  apply Measurable.tsum
  intro x
  apply Measurable.const_mul
  obtain ⟨b,hb⟩ := MulAction.mem_orbit_iff.mp x.property.1
  have he : quarticArchEmbedding x.val = (quarticRationalArchMap b*u) • r := by
    rw [mul_smul,show u • r = _ from hu,←quarticRationalArchMap_smul,hb]
  rw [he]
  exact quarticArchWindowWeight_measurable _ (uniformArchTuple_nonsingular _ _ _ c) _ _
    quarticArchSmallWindow_compact.measurableSet

end SelmerRank.QuarticPoint
