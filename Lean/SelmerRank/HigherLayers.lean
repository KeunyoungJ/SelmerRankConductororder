import SelmerRank.HigherArchUnfold
import SelmerRank.HigherWeilFiberVolume

/-! Positive multiplicity thresholds for a window with overlaps.
They allow the weighted count and the area bound to use one family. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open MeasureTheory Set MulAction
open scoped Classical ENNReal
namespace SelmerRank.HigherSiegel
variable {G X S : Type} [Group G] [MulAction G X]

theorem layer_sum (N d : ℕ) :
    (∑ j : Fin d, if j.val+1 ≤ N then (1:ℝ≥0∞) else 0) = ↑(min d N) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    by_cases h : d+1 ≤ N
    · rw [ite_eq_left h,min_eq_left h,min_eq_left (show d ≤ N by omega),Nat.cast_add,Nat.cast_one]
    · rw [ite_eq_right h,add_zero,min_eq_right (show N ≤ d by omega),min_eq_right (show N ≤ d+1 by omega)]

theorem layer_count (A : Set X) (d : ℕ) :
    (∑ j : Fin d, if ((j.val+1:ℕ):ℕ∞) ≤ A.encard then (1:ℝ≥0∞) else 0) ≤
      (A.encard : ℝ≥0∞) := by
  by_cases ha : A.Finite
  · rw [← ha.cast_ncard_eq]
    simp only [Nat.cast_le,layer_sum,ENat.toENNReal_coe]
    exact Nat.cast_le.mpr (min_le_right _ _)
  · rw [Set.Infinite.encard_eq ha,ENat.toENNReal_top]
    exact le_top

theorem window_count (r f : X) [Finite (stabilizer G r)] (g : G) (W : Set G) :
    Nat.card {h : G // h ∈ W ∧ f = g • (h • r)} ≤ Nat.card (stabilizer G r) := by
  let E := {h : G // h ∈ W ∧ f = g • (h • r)}
  by_cases he : Nonempty E
  · let h := he.some
    let φ : E → stabilizer G r := fun x => ⟨h.val⁻¹*x.val,by
      rw [mem_stabilizer_iff,mul_smul]
      have he' : x.val • r = h.val • r :=
        (MulAction.injective g) (x.property.2.symm.trans h.property.2)
      rw [he',inv_smul_smul]⟩
    exact Nat.card_le_card_of_injective φ (fun _ _ h' => Subtype.ext (mul_left_cancel (congrArg Subtype.val h')))
  · let : IsEmpty E := not_nonempty_iff.mp he
    change Nat.card E ≤ _
    simp


theorem weight_layers [Fintype S] (d : S → ℕ) (s : S) (r f : X)
    [Finite (stabilizer G r)] (g : G) (W : Set G) (B : (Σ s, Fin (d s)) → Prop)
    (hd : 0 < d s) (hcard : d s ≤ Nat.card (stabilizer G r))
    (hB : ∀ j : Fin (d s), (∃ w : Fin (j.val+1) → G, Function.Injective w ∧
      ∀ i, w i ∈ W ∧ f = g • (w i • r)) → B ⟨s,j⟩) :
    weightOf r f g W ≤ ∑ j, if B j then ENNReal.ofReal ((d j.1:ℝ)⁻¹) else 0 := by
  let E := {h : G | h ∈ W ∧ f = g • (h • r)}
  let N := Nat.card ↥E
  have h₁ : weightOf r f g W ≤ (d s:ℝ≥0∞)⁻¹ * ↑(min (d s) N) := by
    by_cases h : d s ≤ N
    · rw [min_eq_left h,ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hd.ne') (by simp)]
      exact weightOf_le_one r f g W
    · rw [min_eq_right (le_of_not_ge h)]
      exact mul_le_mul_of_nonneg_right (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hcard)) zero_le
  refine h₁.trans ?_
  rw [←layer_sum,Finset.mul_sum,Fintype.sum_sigma]
  refine le_trans ?_ (Finset.single_le_sum (f:=fun t => ∑ j : Fin (d t),
    if B ⟨t,j⟩ then ENNReal.ofReal ((d t:ℝ)⁻¹) else 0) (fun _ _ => zero_le) (Finset.mem_univ s))
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · rename_i h
    have he : ((j.val+1:ℕ):ℕ∞) ≤ E.encard := by
      have hl : j.val + 1 ≤ E.ncard := by rwa [← Nat.card_coe_set_eq]
      exact (Nat.cast_le.mpr hl).trans (Set.ncard_le_encard E)
    obtain ⟨u,hu,hi⟩ := (Set.le_encard_iff_exists_fin_injective E _).mp he
    rw [ite_eq_left (hB j ⟨u,hi,hu⟩),mul_one,ENNReal.ofReal_inv_of_pos (by exact_mod_cast hd),
      ENNReal.ofReal_natCast]
  · rw [mul_zero]
    exact zero_le

theorem layer_volume [MeasurableSpace X] (μ : Measure X) (d : ℕ) (A : Fin d → Set X)
    (hA : ∀ j, MeasurableSet (A j)) (u : X → ℝ≥0∞)
    (h : ∀ x, ∑ j, (A j).indicator (1 : X → ℝ≥0∞) x ≤ u x) :
    ENNReal.ofReal (∑ j, μ.real (A j)) ≤ ∫⁻ x, u x ∂μ := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
  refine (Finset.sum_le_sum (fun j _ => ENNReal.ofReal_toReal_le (a:=μ (A j)))).trans ?_
  simp_rw [←lintegral_indicator_one (hA _)]
  rw [← lintegral_finsetSum _ (fun j _ => (show Measurable (1 : X → ℝ≥0∞) from measurable_const).indicator (hA j))]
  exact lintegral_mono h

end SelmerRank.HigherSiegel
