import SelmerRank.HigherLayers
import SelmerRank.QuarticArchMixedHaar
import SelmerRank.HigherWeilLocalFactor

/-! The normalized area in a given sign is the sum over its
soluble branches and their multiplicity layers. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open QuarticArchChart QuarticPoint
variable {K : Type} [Field K] [NumberField K]

def signBase (D : Set (ArchPair K)) (σ : ArchSectionLabels K) :=
  D ∩ mixedPair ⁻¹' tupleBase σ

theorem sign_sum (D : Set (ArchPair K)) (hD : MeasurableSet D) (hr : ∀ p ∈ D, archRegular p) :
    ∑ σ, volume (signBase D σ) = volume D := by
  have he : (⋃ σ : ArchSectionLabels K, signBase D σ) = D := by
    ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨_,hp⟩
      exact hp.1
    · intro hp
      have h := mixedPair_regular (hr p hp)
      rw [← tupleBase_cover,mem_iUnion] at h
      obtain ⟨σ,hσ⟩ := h
      exact ⟨σ,hp,hσ⟩
  have hd : Pairwise (Function.onFun Disjoint (signBase D)) :=
    fun i j h => Set.disjoint_left.mpr fun _ hp hp' =>
      Set.disjoint_left.mp (tupleBase_disjoint h) hp.2 hp'.2
  refine Eq.trans ?_ (congrArg volume he)
  rw [measure_iUnion hd (fun σ => hD.inter ((tupleBase_measurable σ).preimage mixedPair_measurable)),
    tsum_fintype]

def branchCount (σ : ArchSectionLabels K) :=
  Nat.card (ArchSectionIndex σ) * 4^Module.finrank ℚ K

theorem branch_pos (σ : ArchSectionLabels K) : 0 < branchCount σ := by
  let : Nonempty (ArchSectionIndex σ) := ⟨fun v => ⟨false,by simp [archLabelAllowed]⟩⟩
  exact Nat.mul_pos Nat.card_pos (by positivity)

theorem branch_factor (σ : ArchSectionLabels K) :
    (∑ _ : ArchSectionIndex σ, (branchCount σ:ℝ≥0∞)⁻¹) =
      ((4:ℝ≥0∞)^Module.finrank ℚ K)⁻¹ := by
  let : Nonempty (ArchSectionIndex σ) := ⟨fun v => ⟨false,by simp [archLabelAllowed]⟩⟩
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← Nat.card_eq_fintype_card,
    branchCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
      (Or.inl (ENNReal.natCast_ne_top _)),← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _),one_mul]


theorem branch_total
    (D : Set (ArchPair K)) (hD : MeasurableSet D) (hr : ∀ p ∈ D, archRegular p)
    (L : ℝ≥0∞) (U : ∀ σ : ArchSectionLabels K, ArchSectionIndex σ → ℝ≥0∞)
    (h : ∀ σ i, U σ i ≤ L * volume (signBase D σ)) :
    (∑ σ, ∑ i, (branchCount σ:ℝ≥0∞)⁻¹ * U σ i) ≤
      ((4:ℝ≥0∞)^Module.finrank ℚ K)⁻¹ * (L * volume D) := by
  refine (Finset.sum_le_sum (fun σ _ => Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (h σ i) zero_le))).trans_eq ?_
  simp_rw [←Finset.sum_mul,branch_factor,←Finset.mul_sum,sign_sum D hD hr]

theorem layer_total {S X : Type} [Fintype S] [MeasurableSpace X]
    (d : S → ℕ) (hd : ∀ s, 0 < d s) (μ : Measure X)
    (A : (Σ s, Fin (d s)) → Set X) (hA : ∀ j, MeasurableSet (A j))
    (u : S → X → ℝ≥0∞)
    (h : ∀ s x, ∑ j, (A ⟨s,j⟩).indicator (1 : X → ℝ≥0∞) x ≤ u s x) :
    ENNReal.ofReal (∑ j, (d j.1:ℝ)⁻¹ * μ.real (A j)) ≤
      ∑ s, (d s:ℝ≥0∞)⁻¹ * ∫⁻ x, u s x ∂μ := by
  rw [Fintype.sum_sigma,ENNReal.ofReal_sum_of_nonneg (fun s _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) measureReal_nonneg)]
  refine Finset.sum_le_sum fun s _ => ?_
  change ENNReal.ofReal (∑ i : Fin (d s), (d s:ℝ)⁻¹ * μ.real (A ⟨s,i⟩)) ≤ _
  rw [← Finset.mul_sum,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos (by exact_mod_cast hd s),
    ENNReal.ofReal_natCast]
  exact mul_le_mul_of_nonneg_left (layer_volume μ _ (fun j => A ⟨s,j⟩) (fun j => hA _) _ (h s)) zero_le

theorem area_scalar (J : ℚ) (m N : ℕ) (hm : 0 < m) (a b : ℝ≥0∞) (h : a ≠ ⊤) :
    ((m:ℝ≥0∞)^N)⁻¹ * (ENNReal.ofReal ‖J‖ ^ N * (a * b)) =
      ENNReal.ofReal (a.toReal * ‖HigherWeilLocalFactor.scalar J m‖ ^ N) * b := by
  have hm' : ‖(m:ℚ)‖ = (m:ℝ) := by
    change |((m:ℚ):ℝ)| = _
    simp
  rw [HigherWeilLocalFactor.scalar,norm_div,hm',div_pow,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal h,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (norm_nonneg _) _,
    ENNReal.ofReal_pow (by positivity : 0 ≤ (m:ℝ)) _,ENNReal.ofReal_natCast,div_eq_mul_inv]
  ac_rfl

end SelmerRank.HigherSiegel
