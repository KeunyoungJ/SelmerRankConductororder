import SelmerRank.QuarticArchHaar
import SelmerRank.QuarticArchIntegralOrbits

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal Pointwise

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def quarticArchWindowWeight (r f : QuarticArchSpace K) (g : QuarticArchGroup K)
    (W : Set (QuarticArchGroup K)) : ℝ≥0∞ :=
  (Nat.card (stabilizer (QuarticArchGroup K) r):ℝ≥0∞)⁻¹*windowMultiplicity r f g W

theorem quarticArchWindowWeight_measurable (r : QuarticArchSpace K)
    (hr : ∀ v,(r v).nonsingular) (u : QuarticArchGroup K)
    (W : Set (QuarticArchGroup K)) (hW : MeasurableSet W) :
    Measurable (fun g=>quarticArchWindowWeight r (u • r) g W) := by
  let : Finite (stabilizer (QuarticArchGroup K) r) := (quarticArchStabilizer_bound r hr).1
  let : Fintype (stabilizer (QuarticArchGroup K) r) := Fintype.ofFinite _
  unfold quarticArchWindowWeight
  simp_rw [windowMultiplicity_eq]
  apply Measurable.const_mul
  exact Measurable.tsum fun s=>
    (measurable_const.indicator hW).comp ((measurable_inv.mul_const u).mul_const s.val)

theorem quarticBetaArchOrbitUnfolding (q : QuarticAdelicClass K)
    (f : BinaryQuartic K) (hf : f.nonsingular) (r : QuarticArchSpace K)
    (hr : ∀ v,(r v).nonsingular) (u : QuarticArchGroup K)
    (hu : u • r=quarticArchEmbedding f)
    (F W : Set (QuarticArchGroup K))
    (hF : IsFundamentalDomain (quarticBetaArchGroup q) F (quarticArchHaarMeasure K))
    (hW : MeasurableSet W) (hw : W⁻¹=W) :
    (∫⁻ g in F,∑' x : MulAction.orbit (quarticBetaGroup q) f,
        quarticArchWindowWeight r (quarticArchEmbedding x.val) g W ∂quarticArchHaarMeasure K)=
      quarticArchHaarMeasure K W/(Nat.card (stabilizer (quarticBetaGroup q) f):ℝ≥0∞) := by
  let G := QuarticArchGroup K
  let Γ := quarticBetaArchGroup q
  let μ := quarticArchHaarMeasure K
  let : Countable Γ := quarticBetaArchGroup_countable q
  let : Finite (stabilizer G r) := (quarticArchStabilizer_bound r hr).1
  let : Finite (stabilizer G (quarticArchEmbedding f)) :=
    (quarticArchStabilizer_bound _ (quarticArchEmbedding_nonsingular f hf)).1
  let : Finite (stabilizer Γ (u • r)) := by
    rw [hu]
    exact Finite.of_injective (fun a : stabilizer Γ (quarticArchEmbedding f)=>
      (⟨a.val.val,a.property⟩ : stabilizer G (quarticArchEmbedding f)))
      (fun _ _ he=>Subtype.ext (Subtype.ext (congrArg (fun a : stabilizer G (quarticArchEmbedding f)=>a.val) he)))
  have h := normalizedOrbitMultiplicity_integral Γ μ hF r u W hW
  have hterm (g : G) :
      (∑' x : MulAction.orbit (quarticBetaGroup q) f,
        quarticArchWindowWeight r (quarticArchEmbedding x.val) g W)=
        normalizedOrbitMultiplicity Γ r u W g := by
    unfold quarticArchWindowWeight normalizedOrbitMultiplicity
    rw [ENNReal.tsum_mul_left,hu]
    congr 1
    exact (quarticBetaArchOrbitEquiv q f).tsum_eq (fun x=>
      windowMultiplicity r x.val g W)
  simp_rw [hterm]
  rw [h,hw,hu,←Nat.card_congr (quarticBetaArchStabilizerEquiv q f)]

end SelmerRank
