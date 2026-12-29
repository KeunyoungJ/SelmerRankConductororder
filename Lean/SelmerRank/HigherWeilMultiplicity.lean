import SelmerRank.WeilPairAdmissible
import SelmerRank.HigherWeilRepresentation

/-! The local multiplicity is an orbit invariant. Its measurability
follows by computing the measure of a group slice and dividing by the
compact open subgroup volume. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4200
noncomputable section
open MeasureTheory MeasureTheory.Measure Set NumberField Topology Matrix
open scoped Classical NumberField ENNReal Topology

namespace SelmerRank.HigherWeilMultiplicity
open WeilPairAction WeilPairCoset HigherSiegel

variable {K N G : Type} [Field K] [NumberField K] [Group N] [Group G] {m n k d : ℕ}
    (v : FinitePrime K)
local notation "F" => LocalField v

def M (C : Chart F N G m n k d) (U : Subgroup G) (x : Fin d → F) : ℝ≥0∞ :=
  (arrivals v C U x (localVectorIntegral v)).encard

theorem integral_measurable (d : ℕ) : MeasurableSet {x : Fin d → F | localVectorIntegral v x} := by
  have h : {x : Fin d → F | localVectorIntegral v x} =
      ⋂ i : Fin d, (fun x => x i) ⁻¹' (LocalIntegers v : Set F) := by
    ext x
    rw [Set.mem_iInter]
    rfl
  rw [h]
  exact MeasurableSet.iInter fun i => (localRing_isCompact v).isClosed.measurableSet.preimage
    (measurable_pi_apply i)

variable (C : Chart (LocalField v) N G m n k d) (U : Subgroup G)

theorem M_cosets (x : Fin d → F) :
    letI := C.action
    M v C U x = (ENat.card (AdmissibleCoset U x id (localVectorIntegral v)) : ℝ≥0∞) := by
  let := C.action
  exact congrArg ENat.toENNReal (ENat.card_congr
    (WeilPairAdmissible.arrival v C U x (localVectorIntegral v)).symm)

theorem invariant (g : G) (x : Fin d → F) : M v C U (C.act g x) = M v C U x := by
  let := C.action
  rw [M_cosets,M_cosets]
  exact congrArg ENat.toENNReal
    (ENat.card_congr (AdmissibleCoset.translateEquiv U g x (localVectorIntegral v)))

theorem finite (x : Fin d → F) (h : Finite (arrivals v C U x (localVectorIntegral v))) :
    M v C U x = (Nat.card (arrivals v C U x (localVectorIntegral v)) : ℝ≥0∞) := by
  change (ENat.card (arrivals v C U x (localVectorIntegral v)) : ℝ≥0∞) = _
  rw [ENat.card_eq_coe_natCard,ENat.toENNReal_coe]

theorem active (x : Fin d → F) (h : Finite (arrivals v C U x (localVectorIntegral v)))
    (hp : ∃ g : G, localVectorIntegral v (C.act g x)) :
    M v C U x ≠ 0 ∧ M v C U x ≠ ⊤ := by
  obtain ⟨g,hg⟩ := hp
  have : Nonempty (arrivals v C U x (localVectorIntegral v)) := ⟨⟨coset U g,g,hg,rfl⟩⟩
  rw [finite v C U x h]
  exact ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne',ENNReal.natCast_ne_top _⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem joint (hm : Continuous (matrix C))
    (ha : ∀ g x, matrix C g *ᵥ x = C.act g x) :
    Continuous (fun p : G × (Fin d → F) => C.act p.1⁻¹ p.2) := by
  simp_rw [←ha]
  unfold Matrix.mulVec
  exact continuous_pi fun i => continuous_finsetSum _ fun j _ =>
    (((continuous_apply j).comp ((continuous_apply i).comp (hm.comp continuous_fst.inv))).mul
      ((continuous_apply j).comp continuous_snd))

variable [MeasurableSpace G] [BorelSpace G]

theorem measurable (μ : Measure G) [SFinite μ] (b : ℝ≥0∞) (hb : b ≠ 0) (hb' : b ≠ ⊤)
    (hm : Continuous (matrix C)) (ha : ∀ g x, matrix C g *ᵥ x = C.act g x)
    (hmass : ∀ x, μ {g | localVectorIntegral v (C.act g⁻¹ x)} = M v C U x * b) :
    Measurable (M v C U) := by
  have he : M v C U = fun x => μ {g | localVectorIntegral v (C.act g⁻¹ x)} * b⁻¹ := by
    funext x
    rw [hmass,mul_assoc,ENNReal.mul_inv_cancel hb hb',mul_one]
  rw [he]
  have h := (integral_measurable v d).preimage (joint v C hm ha).measurable
  exact (measurable_measure_prodMk_right (μ:=μ) h).mul_const _

end SelmerRank.HigherWeilMultiplicity
