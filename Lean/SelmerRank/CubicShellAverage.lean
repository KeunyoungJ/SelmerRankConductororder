import SelmerRank.CubicShellTally
import SelmerRank.CubicSelmer

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField MulAction MeasureTheory
open scoped Classical MatrixGroups NumberField ENNReal

namespace SelmerRank.CubicPoint
open QuarticPoint CubicArchVolume CubicSiegel
variable {K : Type} [Field K] [NumberField K]

theorem cubicSmallWindow_haar (d : ℝ) (hd : 0 < d)
    (hdet : ∀ v : InfinitePlace K, ∀ M : Mat3 v.Completion, cubicWindowBox d M → M.det ≠ 0) :
    cubicArchHaarMeasure K (cubicSmallWindow K d) ≠ 0 ∧
    cubicArchHaarMeasure K (cubicSmallWindow K d) ≠ ⊤ :=
  ⟨(Measure.measure_pos_of_mem_nhds (cubicArchHaarMeasure K) (cubicSmallWindow_mem_nhds d hd)).ne',
    (cubicSmallWindow_compact d hdet).measure_lt_top.ne⟩

variable (a : IntegralContent K) (Z d : ℝ)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hZ : 0 < Z) (hd : 0 < d)
    (hdet : ∀ v : InfinitePlace K, ∀ M : Mat3 v.Completion, cubicWindowBox d M → M.det ≠ 0)

include hInv hZ hdet in
theorem cubicBodyOrbitTally_measurable (q : CubicAdelicClass K) {p : Pair K} (o : CubicSolubleOrbits p) :
    Measurable (fun g => cubicBodyOrbitTally a Z d q g o) := by
  let : Countable (TernaryCubic K) := cubic_countable
  obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
  obtain ⟨hn,hp,_⟩ := o.out.property
  obtain ⟨u,hu⟩ := cubicShellSection_equivalent v₀ (hInv v₀) o.out.val hn _ (cubicShellScale_pos (K:=K) Z hZ)
  rw [hp] at hu
  let r := cubicShellSection (archPairOf p) (cubicShellScale K Z)
  let : Finite (stabilizer (CubicArchGroup K) r) := ((cubicTail_stabilizer_bound (K:=K) hInv).choose_spec o.out.val hn r u hu).1
  unfold cubicBodyOrbitTally
  apply Measurable.tsum
  intro x
  obtain ⟨b,hb⟩ := x.property.1
  have he : (cubicRationalArchMap b * u) • r = archEmbed x.val := by
    rw [mul_smul,hu,←cubicRationalArchMap_smul]
    exact congrArg archEmbed hb
  rw [←he]
  exact (cubicArchWindowWeight_measurable r _ _ (cubicSmallWindow_compact d hdet).measurableSet).const_mul _

def cubicBodyPairTally (p : Pair K) (q : CubicAdelicClass K) (g : CubicArchGroup K) : ℝ≥0∞ :=
  ∑' o : CubicSolubleOrbits p, cubicBodyOrbitTally a Z d q g o

def cubicBodyAverage (F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q))
    (T : Finset (Pair K)) (U : Pair K → ℝ) : ℝ≥0∞ :=
  (cubicArchHaarMeasure K (cubicSmallWindow K d))⁻¹ *
    ∑' q : CubicAdelicClass K, ∫⁻ g in (F q).F, cubicBodyTally a Z d q g T U ∂cubicArchHaarMeasure K

def cubicArithmeticOrbitCount (p : Pair K) : ℝ≥0∞ :=
  ∑' _ : CubicSolubleOrbits p, (Nat.card {P : (shortCurve p).toAffine.Point // 3 • P = 0}:ℝ≥0∞)⁻¹

variable (F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q))
include hInv hZ hd hdet in
theorem cubicArithmeticOrbitCount_body (p : Pair K) [Finite (CubicSolubleOrbits p)]
    (ha : contentIdeal p = (a.val : NFFractionalIdeal K)) :
    (cubicArchHaarMeasure K (cubicSmallWindow K d))⁻¹ *
      (∑' q : CubicAdelicClass K, ∫⁻ g in (F q).F, cubicBodyPairTally a Z d p q g ∂cubicArchHaarMeasure K) =
      cubicArithmeticOrbitCount p := by
  unfold cubicBodyPairTally cubicArithmeticOrbitCount
  simp_rw [fun q => lintegral_tsum (μ:=(cubicArchHaarMeasure K).restrict (F q).F)
    (fun o : CubicSolubleOrbits p => (cubicBodyOrbitTally_measurable a Z d hInv hZ hdet q o).aemeasurable)]
  rw [ENNReal.tsum_comm,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro o
  obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
  obtain ⟨hn,hp,hs⟩ := o.out.property
  have hm := cubicShellOrbitMass hInv o.out.val hn a (by rw [hp]; exact ha) hs F
    (cubicShellScale K Z) d (cubicShellScale_pos (K:=K) Z hZ) hdet
  rw [hp] at hm
  unfold cubicBodyOrbitTally
  rw [hm,CubicDescent.normalizedStabilizer_card v₀ (hInv v₀) _ hn,hp,div_eq_mul_inv,←mul_assoc]
  obtain ⟨h₀,htop⟩ := cubicSmallWindow_haar d hd hdet
  rw [ENNReal.inv_mul_cancel h₀ htop,one_mul]

include hInv hZ hd hdet in
theorem cubicBodyAverage_eq
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (T : Finset (Pair K)) (U : Pair K → ℝ)
    (hf : ∀ p ∈ T, Finite (CubicSolubleOrbits p))
    (ht : ∀ p ∈ T, contentIdeal p = (a.val : NFFractionalIdeal K) ∧
      quarticShellSlice a Z (archPairOf p)) :
    cubicBodyAverage a Z d F T U =
      ∑' p : T, ENNReal.ofReal (U p.val) * cubicArithmeticOrbitCount p.val := by
  let : ∀ p : T, Finite (CubicSolubleOrbits p.val) := fun p => hf p.val p.property
  have e (q : CubicAdelicClass K) :
      (∫⁻ g in (F q).F, cubicBodyTally a Z d q g T U ∂cubicArchHaarMeasure K) =
      ∑' p : T, ENNReal.ofReal (U p.val) *
        (∫⁻ g in (F q).F, cubicBodyPairTally a Z d p.val q g ∂cubicArchHaarMeasure K) := by
    simp_rw [fun g => cubicBodyTally_eq a Z d q hInv hs g T U (fun p hp => (ht p hp).2)]
    have hh (p : T) : Measurable (cubicBodyPairTally a Z d p.val q) :=
      Measurable.tsum fun o => cubicBodyOrbitTally_measurable a Z d hInv hZ hdet q o
    refine (lintegral_tsum (μ:=(cubicArchHaarMeasure K).restrict (F q).F)
      (fun p : T => ((hh p).const_mul (ENNReal.ofReal (U p.val))).aemeasurable)).trans ?_
    exact tsum_congr fun p => lintegral_const_mul _ (hh p)
  unfold cubicBodyAverage
  simp_rw [e]
  rw [ENNReal.tsum_comm,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  rw [←cubicArithmeticOrbitCount_body a Z d hInv hZ hd hdet F p.val (ht p.val p.property).1,
    ENNReal.tsum_mul_left,mul_left_comm]

theorem cubicArithmeticOrbitCount_eq (p : Pair K) [Finite (CubicSolubleOrbits p)] :
    cubicArithmeticOrbitCount p =
      (Nat.card (CubicSolubleOrbits p):ℝ≥0∞) /
        (Nat.card {P : (shortCurve p).toAffine.Point // 3 • P = 0}:ℝ≥0∞) := by
  let : Fintype (CubicSolubleOrbits p) := Fintype.ofFinite _
  rw [cubicArithmeticOrbitCount,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.card_eq_fintype_card (α:=CubicSolubleOrbits p),div_eq_mul_inv]

end SelmerRank.CubicPoint
