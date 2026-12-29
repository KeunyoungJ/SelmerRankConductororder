import SelmerRank.CubicRayGeometry
import SelmerRank.ArchSignedCut

/-! Sign sectors of the fundamental cone. Reflection in any set of real
coordinates preserves the cutoff and the archimedean volume. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set Module
open scoped Classical NumberField Topology ENNReal
namespace SelmerRank.HigherRecord
open CubicRayGeometry
variable {K : Type} [Field K] [NumberField K]

def raySign (p : mixedSpace K) : RealPlaces K → Bool := fun v => decide (p.1 v < 0)

def raySector (s : RealPlaces K → Bool) : Set (mixedSpace K) := {p | raySign p = s}

theorem ray_sector_definable (s : RealPlaces K → Bool) :
    RealExpRegion (mixedSpace K) (fun p => p ∈ raySector s) := by
  rw [show (fun p : mixedSpace K => p ∈ raySector s) = fun p => ∀ v, raySign p v = s v by
    funext p; exact propext funext_iff]
  apply RealExpRegion.all
  intro v
  cases h : s v
  · have he : (fun p : mixedSpace K => raySign p v = false) = fun p => 0 ≤ p.1 v := by
      funext p
      simp [raySign]
    rw [he]
    exact RealExpRegion.le (RealExpScalar.const 0) (RealExpScalar.linear (realPlaceLinear v))
  · have he : (fun p : mixedSpace K => raySign p v = true) = fun p => p.1 v < 0 := by
      funext p
      simp [raySign]
    rw [he]
    exact RealExpRegion.lt (RealExpScalar.linear (realPlaceLinear v)) (RealExpScalar.const 0)

theorem ray_sector_measurable (s : RealPlaces K → Bool) : MeasurableSet (raySector s) := by
  rw [show raySector s = ⋂ v : RealPlaces K, {p | raySign p v = s v} by
    ext p
    simp [raySector,funext_iff]]
  apply MeasurableSet.iInter
  intro v
  cases h : s v
  · have he : {p : mixedSpace K | raySign p v = false} = {p | 0 ≤ p.1 v} := by ext; simp [raySign]
    rw [he]
    exact measurableSet_le measurable_const ((continuous_apply v).comp continuous_fst).measurable
  · have he : {p : mixedSpace K | raySign p v = true} = {p | p.1 v < 0} := by ext; simp [raySign]
    rw [he]
    exact measurableSet_lt ((continuous_apply v).comp continuous_fst).measurable measurable_const

omit [NumberField K] in
theorem ray_sector_smul (x : mixedSpace K) (c : ℝ) (hc : 0 < c) :
    raySign (c • x) = raySign x := by
  funext v
  have h : c * x.1 v < 0 ↔ x.1 v < 0 := by simpa using (mul_lt_mul_iff_right₀ (b:=x.1 v) (c:=0) hc)
  simp [raySign,smul_eq_mul,h]

theorem ray_sign_nonzero (x : mixedSpace K) (hx : x ∈ fundamentalCone K) (v : RealPlaces K) :
    x.1 v ≠ 0 := by
  have h := fundamentalCone.normAtPlace_pos_of_mem hx v.val
  rw [normAtPlace_apply_of_isReal v.property] at h
  exact norm_pos_iff.mp h

theorem ray_sector_reflect (x : mixedSpace K) (hx : x ∈ fundamentalCone K)
    (s : RealPlaces K → Bool) :
    raySign (negAt {v | s v = true} x) = (fun _ => false) ↔ raySign x = s := by
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro v
  have hn := ray_sign_nonzero x hx v
  cases h : s v <;> simp [raySign,h]
  exact ⟨fun h => lt_of_le_of_ne h hn,le_of_lt⟩

theorem ray_sector_volume (s : RealPlaces K → Bool) :
    volume.real (fundamentalCone.normLeOne K ∩ raySector s) =
      volume.real (fundamentalCone.normLeOne K ∩ raySector (fun _ => false)) := by
  let V := {v | s v = true}
  have he : (negAt V) ⁻¹' (fundamentalCone.normLeOne K ∩ raySector (fun _ => false)) =
      fundamentalCone.normLeOne K ∩ raySector s := by
    ext x
    simp only [mem_preimage,mem_inter_iff,norm_negAt,raySector,mem_ofPred_eq]
    have hx : negAt V x ∈ fundamentalCone K ↔ x ∈ fundamentalCone K := by
      constructor
      · exact fun h => fundamentalCone.mem_of_normAtPlace_eq h (fun v => (normAtPlace_negAt V x v).symm)
      · exact fun h => fundamentalCone.mem_of_normAtPlace_eq h (fun v => normAtPlace_negAt V x v)
    rw [hx]
    exact and_congr_right (fun h => ray_sector_reflect _ h.1 s)
  rw [←he]
  have hm : MeasurableSet (fundamentalCone.normLeOne K) := by
    rw [show fundamentalCone.normLeOne K = cut K 1 by ext; rw [fundamentalCone.mem_normLeOne]; rfl]
    exact cut_measurable _
  exact (volume_preserving_negAt (s:=V)).measureReal_preimage
    (hm.inter (ray_sector_measurable _)).nullMeasurableSet

end SelmerRank.HigherRecord

