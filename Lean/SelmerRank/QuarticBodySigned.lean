import SelmerRank.QuarticBodyTail

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


variable (hC : LocalConductorInput K) (X : ℝ) (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z)

def quarticBodySigned (U : IsoClass K → ℝ) (q : QuarticAdelicClass K)
    (g : QuarticArchGroup K) : ℝ :=
  quarticBodySum a Z hZ q g (fun x =>
    quarticFullVectorWeight a (quarticBodyVector q x) * quarticBodyFactor hC X U x.val)

theorem quarticBodyTally_measurable (q : QuarticAdelicClass K)
    (T : Finset (Pair K)) (U : Pair K → ℝ)
    (hf : ∀ p ∈ T, Finite (SolubleOrbits p))
    (ht : ∀ p ∈ T, quarticShellSlice a Z (archPairOf p)) :
    Measurable (fun g => quarticBodyTally a Z hZ q g T U) := by
  simp_rw [quarticBodyTally_eq]
  apply Measurable.tsum
  intro p
  let : Finite (SolubleOrbits p.val) := hf p.val p.property
  exact (quarticBodyPairTally_measurable a Z hZ p.val (ht _ p.property) q).const_mul _

variable (F : QuarticAdelicClass K → Set (QuarticArchGroup K))
  (hF : ∀ q, IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K))
include hF

theorem quarticBodyTally_lintegral_ne_top (q : QuarticAdelicClass K)
    (T : Finset (Pair K)) (U : Pair K → ℝ)
    (hf : ∀ p ∈ T, Finite (SolubleOrbits p))
    (ht : ∀ p ∈ T, contentIdeal p = (a.val : NFFractionalIdeal K) ∧
      quarticShellSlice a Z (archPairOf p)) :
    (∫⁻ g in F q, quarticBodyTally a Z hZ q g T U ∂quarticArchHaarMeasure K) ≠ ⊤ := by
  have hb : quarticBodyAverage a Z hZ F T U ≠ ⊤ := by
    rw [quarticBodyAverage_eq a Z hZ F hF T U hf ht,tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ENNReal.ne_top_of_tsum_ne_top (f:=fun q' : QuarticAdelicClass K =>
    ∫⁻ g in F q', quarticBodyTally a Z hZ q' g T U ∂quarticArchHaarMeasure K) ?_ q
  intro he
  apply hb
  rw [quarticBodyAverage,he,ENNReal.mul_top (ENNReal.inv_ne_zero.mpr quarticArchSmallWindow_haar.2)]

theorem quarticBodySigned_integral (U : IsoClass K → ℝ)
    (hf : ∀ p ∈ quarticBodySample hC a X Z, Finite (SolubleOrbits p)) :
    let T := quarticBodySample hC a X Z
    (∀ q, IntegrableOn (quarticBodySigned hC X a Z hZ U q) (F q) (quarticArchHaarMeasure K)) ∧
    (quarticBodyAverage a Z hZ F T (U ∘ pairClass)).toReal -
      (quarticBodyAverage a Z hZ F T ((-U) ∘ pairClass)).toReal =
      ((quarticArchHaarMeasure K).real (quarticArchSmallWindow K))⁻¹ *
        ∑' q : QuarticAdelicClass K,
          ∫ g in F q, quarticBodySigned hC X a Z hZ U q g ∂quarticArchHaarMeasure K := by
  intro T
  let μ := quarticArchHaarMeasure K
  let H := fun (u : IsoClass K → ℝ) (q : QuarticAdelicClass K) (g : QuarticArchGroup K) =>
    quarticBodyTally a Z hZ q g T (u ∘ pairClass)
  have ht (p : Pair K) (hp : p ∈ T) :
      contentIdeal p = (a.val : NFFractionalIdeal K) ∧ quarticShellSlice a Z (archPairOf p) := by
    have h := (quarticBodySample_mem hC a X Z p).mp hp
    exact ⟨h.1,h.2.1⟩
  have hm (u q) : Measurable (H u q) :=
    quarticBodyTally_measurable a Z hZ q T _ hf (fun p hp => (ht p hp).2)
  have hn (u q) : (∫⁻ g in F q, H u q g ∂μ) ≠ ⊤ :=
    quarticBodyTally_lintegral_ne_top a Z hZ F hF q T _ hf ht
  have hi (u q) : Integrable (fun g => (H u q g).toReal) (μ.restrict (F q)) :=
    integrable_toReal_of_lintegral_ne_top (hm u q).aemeasurable (hn u q)
  have he (q : QuarticAdelicClass K) :
      quarticBodySigned hC X a Z hZ U q = fun g => (H U q g).toReal - (H (-U) q g).toReal :=
    funext fun g => (quarticBodyTally_real a Z hZ q g hC X U).symm
  refine ⟨fun q => by rw [he q]; exact (hi U q).sub (hi (-U) q),?_⟩
  have hh (u : IsoClass K → ℝ) :
      (quarticBodyAverage a Z hZ F T (u ∘ pairClass)).toReal =
        (μ.real (quarticArchSmallWindow K))⁻¹ *
          ∑' q : QuarticAdelicClass K, (∫⁻ g in F q, H u q g ∂μ).toReal := by
    rw [quarticBodyAverage,ENNReal.toReal_mul,ENNReal.toReal_inv,←ENNReal.tsum_toReal_eq (hn u)]
    rfl
  let : Finite (QuarticAdelicClass K) := quarticAdelicClass_finite
  let : Fintype (QuarticAdelicClass K) := Fintype.ofFinite _
  rw [hh,hh,←mul_sub,tsum_fintype,tsum_fintype,tsum_fintype,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [he q,integral_sub (hi U q) (hi (-U) q),integral_toReal (hm U q).aemeasurable
      (ae_lt_top (hm U q) (hn U q)),integral_toReal (hm (-U) q).aemeasurable
      (ae_lt_top (hm (-U) q) (hn (-U) q))]

/-- A real signed integral of the normalized, integral coefficient points
with the actual local product, conductor, torsion and rational-root cuts. -/
theorem arithmeticOrbitShell_signed (hm : HasseMinkowskiTernaryInput K)
    (hfin : ∀ E : IsoClass K, Finite (SelmerClasses (shortCurve E.out) 2))
    (U : ℝ → IsoClass K → ℝ) (c : ClassGroup (𝓞 K)) :
    let a := chosenContent c
    (∀ q, IntegrableOn (quarticBodySigned hC X a Z hZ (U X) q) (F q) (quarticArchHaarMeasure K)) ∧
    arithmeticOrbitShell hC U c X Z =
      ((quarticArchHaarMeasure K).real (quarticArchSmallWindow K))⁻¹ *
        ∑' q : QuarticAdelicClass K,
          ∫ g in F q, quarticBodySigned hC X a Z hZ (U X) q g ∂quarticArchHaarMeasure K := by
  intro b
  have hf (p : Pair K) (_ : p ∈ quarticBodySample hC b X Z) : Finite (SolubleOrbits p) := by
    let : Finite (SelmerClasses (shortCurve (pairClass p).out) 2) := hfin (pairClass p)
    exact (orbitCount_eq p hm).1
  have h := quarticBodySigned_integral hC X b Z hZ F hF (U X) hf
  exact ⟨h.1,(arithmeticOrbitShell_body hC hm hfin U c X Z hZ F hF).trans h.2⟩

end SelmerRank.QuarticPoint
