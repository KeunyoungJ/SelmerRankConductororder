import SelmerRank.QuarticCellRational
import SelmerRank.QuarticCompletedPairVolume

set_option autoImplicit false
noncomputable section
open NumberField Set MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)

def quarticCompletedCellEvent : Set (QuarticFinitePairSpace K) :=
  Set.univ.pi (fun v => quarticIntegralPairCast v '' cellLocalEvent R H Γ i.1 i.2.1 v)

theorem quarticCompletedCellEvent_measurable (hR : LocalRootStability R) :
    MeasurableSet (quarticCompletedCellEvent R H Γ i) := by
  let := finitePrime_countable (K := K)
  exact MeasurableSet.univ_pi (fun v => (quarticIntegralPairCast_measurableEmbedding v).measurableSet_image.mpr
    (cellLocalEvent_measurable R H hR Γ i.1 i.2.1 v))

theorem quarticCompletedCellEvent_preimage :
    quarticFinitePairCast ⁻¹' quarticCompletedCellEvent R H Γ i = cellFiniteEvent R H Γ i := by
  ext x
  simp only [Set.mem_preimage,quarticCompletedCellEvent,cellFiniteEvent,Set.mem_univ_pi,quarticFinitePairCast]
  constructor
  · intro h v
    obtain ⟨q,hq,he⟩ := h v
    exact (quarticIntegralPairCast_measurableEmbedding v).injective he ▸ hq
  · exact fun h v => ⟨x v,h v,rfl⟩

/-- Weight on the preimage of the finite condition is the normalized local
pair mass times the same Euler factor that occurs for the unit test. -/
theorem quarticCompletedCellEvent_mass (hR : LocalRootStability R) (a : IntegralContent K)
    (hI : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K) :
    let F := quarticNormalizeFinitePair a ∘ quarticFinitePairMap
    ((vectorLaw K 5).withDensity (fun y => ENNReal.ofReal (quarticFullVectorWeight a y)))
      (F ⁻¹' quarticCompletedCellEvent R H Γ i) =
      (ENNReal.ofReal (∏' v : FinitePrime K,quarticLocalPushforwardFactor v) *
        ENNReal.ofReal (((excessNorm a)^10)⁻¹)) * (rawPairHaarLaw K) (cellFiniteEvent R H Γ i) := by
  dsimp only
  let F := quarticNormalizeFinitePair a ∘ quarticFinitePairMap
  have hF : Measurable F := (quarticNormalizeFinitePair_measurable a).comp quarticFinitePairMap_measurable
  have hE := quarticCompletedCellEvent_measurable R H Γ i hR
  have hs : cellFiniteEvent R H Γ i ⊆ Set.univ.pi (fun v => localGoodPair v) :=
    fun _ hx v hv => (hx v hv).1
  rw [← Measure.map_apply hF hE,
    quarticFiniteHaar_normalized_pushforward a hI hM, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply quarticFinitePairCast_measurable hE,
    quarticCompletedCellEvent_preimage R H Γ i,
    Measure.restrict_apply (quarticCompletedCellEvent_preimage R H Γ i ▸ hE.preimage
      quarticFinitePairCast_measurable), inter_eq_left.mpr hs]
  rfl

end SelmerRank.QuarticPoint
