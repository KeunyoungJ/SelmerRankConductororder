import SelmerRank.HigherRaySign

/-! Lattice discrepancy and the common leading volume in each sign sector. -/
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 5000
noncomputable section
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem
open MeasureTheory Module Set
open scoped NumberField Classical nonZeroDivisors Topology ENNReal

namespace SelmerRank.HigherRecord
open CubicRayGeometry
variable {K : Type} [Field K] [NumberField K]

open scoped Pointwise

def rayFamily (s : RealPlaces K → Bool) (z : (ℝ × mixedSpace K) × (index K → ℝ)) : Prop :=
  family z ∧ translate K z ∈ raySector s

theorem ray_family_definable (s : RealPlaces K → Bool) : RealExpRegion _ (rayFamily s) :=
  family_definable.and ((ray_sector_definable s).comp (translate K))

theorem ray_family_bounded (s : RealPlaces K → Bool) (t : ℝ × mixedSpace K) :
    Bornology.IsBounded {x | rayFamily s (t,x)} :=
  (family_bounded t).subset fun _ h => h.1

theorem ray_discrepancy (s : RealPlaces K → Bool) (hBW : BarroeroWidmerInput) (A : IntegralContent K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : ℝ) (t : mixedSpace K), 1 ≤ X →
      latticeDiscrepancy (lattice A) {x | rayFamily s ((X,t),x)} ≤
        C*X^(1-(Module.finrank ℚ K:ℝ)⁻¹) := by
  let : Nonempty (index K) := Fintype.card_pos_iff.mp
    (by rw [archCoordinates_index_card]; exact Module.finrank_pos)
  obtain ⟨B,hB,h⟩ := hBW (index K) (ℝ × mixedSpace K) (rayFamily s) (ray_family_definable s) (ray_family_bounded s)
  obtain ⟨R,hR,hbox⟩ := family_box (K:=K)
  obtain ⟨d,hd,hsep⟩ := lattice_separation A
  obtain ⟨C,hC,hp⟩ := projected_bound archCoordinates_index_card (lattice A) hR hd hsep
  refine ⟨B*C,mul_nonneg hB hC,?_⟩
  intro X t hX
  apply (h (X,t) (lattice A)).trans
  rw [mul_assoc B]
  exact mul_le_mul_of_nonneg_left
    (hp X (coords K t) _ hX (fun x hx => hbox X t (zero_lt_one.trans_le hX) x hx.1)) hB

theorem ray_family_volume (s : RealPlaces K → Bool) {X : ℝ} (hX : 0 < X) (t : mixedSpace K) :
    volume.real {x | rayFamily s ((X,t),x)} = X*volume.real (fundamentalCone.normLeOne K ∩ raySector (fun _ => false)) := by
  have hmp : MeasurePreserving ((coords K).toHomeomorph.toMeasurableEquiv) :=
    coords_measurePreserving
  change volume.real ((coords K).symm ⁻¹' ((fun p : mixedSpace K => p+t) ⁻¹' (cut K X ∩ raySector s))) = _
  have ht : MeasurableSet ((fun p : mixedSpace K => p+t) ⁻¹' (cut K X ∩ raySector s)) :=
    ((cut_measurable X).inter (ray_sector_measurable s)).preimage (continuous_id.add continuous_const).measurable
  have he := hmp.symm.measureReal_preimage ht.nullMeasurableSet
  change volume.real ((coords K).symm ⁻¹' ((fun p : mixedSpace K => p+t) ⁻¹' (cut K X ∩ raySector s))) = _ at he
  have hs : cut K X ∩ raySector s =
      (X ^ (Module.finrank ℚ K:ℝ)⁻¹) • (fundamentalCone.normLeOne K ∩ raySector s) := by
    have hp : 0 < X ^ (Module.finrank ℚ K:ℝ)⁻¹ := by positivity
    ext x
    rw [mem_inter_iff,cut_eq hX,Set.mem_smul_set_iff_inv_smul_mem₀ hp.ne',
      Set.mem_smul_set_iff_inv_smul_mem₀ hp.ne',mem_inter_iff]
    exact and_congr_right (fun _ => by simp only [raySector,mem_ofPred_eq,
      ray_sector_smul x _ (inv_pos.mpr hp)])
  rw [he,← ray_sector_volume s, Measure.real_def, measure_preimage_add_right, hs,
    Measure.addHaar_smul_of_nonneg _ (Real.rpow_nonneg hX.le _), mixedEmbedding.finrank,
    Real.rpow_inv_natCast_pow hX.le Module.finrank_pos.ne', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hX.le]
  rfl

end SelmerRank.HigherRecord

