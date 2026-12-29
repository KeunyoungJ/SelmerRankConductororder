import SelmerRank.HigherWeilWeight
import SelmerRank.HigherWeilFiniteStabilizer
import SelmerRank.HigherWeilMultiplicity
import SelmerRank.HigherWeilArrivalMeasure

/-! Actual weighted integral on one family of local orbits. The finite
stabilizer condition follows from the arrival bound and local injectivity.
No constancy of stabilizers or multiplicities is required. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4500
noncomputable section
open MeasureTheory MeasureTheory.Measure Set NumberField Topology Matrix
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank.HigherWeilIntegralWeight
open HigherWeilPatchVolume HigherWeilOrbitVolume HigherWeilMultiplicity
open WeilPairAction WeilPairCoset HigherSiegel

variable {K N G : Type} [Field K] [NumberField K] [Group N] [Group G] {m n k d : ℕ}
    (v : FinitePrime K)
local notation "F" => LocalField v

def region (C : Chart F N G m n k d) (σ : (Fin 2 → F) → Fin d → F) (T : Set (Fin 2 → F)) :=
  (HigherWeilPatchVolume.orbit C.act σ) '' (univ ×ˢ T) ∩ {x | localVectorIntegral v x}

def stab (C : Chart F N G m n k d) (x : Fin d → F) : ℕ :=
  letI := C.action
  Nat.card (MulAction.stabilizer G x)

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G]

theorem integral (C : Chart F N G m n k d) (U : Subgroup G) (hu : IsCompact (U : Set G))
    (μ : Measure G) [SFinite μ] (b : ℝ≥0∞) (hb : b ≠ 0) (hb' : b ≠ ⊤)
    (hm : Continuous (matrix C)) (ha : ∀ g x, matrix C g *ᵥ x = C.act g x)
    (hmass : ∀ x, μ {g | localVectorIntegral v (C.act g⁻¹ x)} = M v C U x * b)
    (σ : (Fin 2 → F) → Fin d → F) (T : Set (Fin 2 → F)) (hT : MeasurableSet T)
    (hs : Separate (HigherWeilPatchVolume.orbit C.act σ) T) (c : F)
    (h : ∀ z ∈ T, ∀ g, Around v μ (HigherWeilPatchVolume.orbit C.act σ) c g z)
    (hf : ∀ z ∈ T, Finite (arrivals v C U (σ z) (localVectorIntegral v)))
    (hp : ∀ z ∈ T, ∃ g, localVectorIntegral v (C.act g (σ z))) :
    MeasurableSet (region v C σ T) ∧ Measurable (M v C U) ∧
    (∫⁻ y in region v C σ T, (M v C U y)⁻¹ ∂localFieldVectorHaar v d) =
      ENNReal.ofReal ‖c‖ * (b * ∫⁻ z in T,
        (stab v C (σ z) : ℝ≥0∞)⁻¹ ∂localFieldVectorHaar v 2) := by
  let := C.action
  have hM := HigherWeilMultiplicity.measurable v C U μ b hb hb' hm ha hmass
  have hP := integral_measurable v d
  refine ⟨?_,hM,?_⟩
  · exact (HigherWeilFiberVolume.area (MeasurableSet.univ.prod hT)
      (fun x hx => h x.2 hx.2 x.1)).2.1.inter hP
  · exact HigherWeilWeight.stabilizer σ (fun _ => rfl) hs hT hP
      (fun x hx => h x.2 hx.2 x.1) _ hM b hb' (fun z _ => hmass (σ z))
      (fun z _ g => invariant v C U g⁻¹ (σ z))
      (fun z hz => active v C U _ (hf z hz) (hp z hz))
      (fun z hz => HigherWeilFiniteStabilizer.finite v C U hu σ z
        (localVectorIntegral v) (hf z hz) (hp z hz) (h z hz))

end SelmerRank.HigherWeilIntegralWeight
