import SelmerRank.HigherArchReparam
import SelmerRank.HigherArchTorusBound

/-! Take the limit after the local area bound has been assembled. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace SelmerRank.HigherSiegel

theorem sharp_power (d : ℕ) (x y : ℝ≥0∞)
    (h : ∀ η : ℝ, 1 < η → x ≤ ENNReal.ofReal η ^ d * y) :
    x ≤ y := by
  have hη : Tendsto (fun a : ℝ => ENNReal.ofReal a ^ d) (𝓝[>] 1) (𝓝 1) := by
    have hr : Tendsto (fun a : ℝ => a ^ d) (𝓝[>] 1) (𝓝 1) := by
      have h₀ : Tendsto (fun a : ℝ => a) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
      simpa using h₀.pow d
    have hc := (ENNReal.continuous_ofReal.tendsto 1).comp hr
    rw [ENNReal.ofReal_one] at hc
    apply hc.congr'
    filter_upwards [eventually_mem_nhdsWithin] with a ha
    exact ENNReal.ofReal_pow (zero_le_one.trans (le_of_lt ha)) _
  have ht := ENNReal.Tendsto.mul_const hη (b:=y) (Or.inl one_ne_zero)
  rw [one_mul] at ht
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun η hη => h η hη)

theorem sharp_area {X Y : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f : X → Y) (S : Set X) (hS : MeasurableSet S)
    (J : ℝ≥0∞)
    (h : ∀ η : ℝ, 1 < η → ∀ x ∈ S, ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f (S ∩ U) ∧
      ∀ T ⊆ S ∩ U, MeasurableSet T → ν (f '' T) ≤
        (ENNReal.ofReal η * J * ENNReal.ofReal η ^ 4) * μ T) :
    (∫⁻ y, HigherWeilFiberVolume.count f S y ∂ν) ≤ J * μ S := by
  apply sharp_power 5
  intro η hη
  exact (area_le μ ν f S hS _ (h η hη)).trans_eq (by ring)

end SelmerRank.HigherSiegel
