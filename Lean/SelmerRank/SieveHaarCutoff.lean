import SelmerRank.SieveIndices

set_option autoImplicit false
noncomputable section
open NumberField Filter
open scoped NumberField Classical Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem mem_signedSieveCutoff (Y : ℝ) (a : LocalExponentList K) :
    a ∈ signedSieveCutoff K Y ↔ signedSieveNorm a ≤ Y :=
  Set.Finite.mem_toFinset _

theorem signedSieveCutoff_card :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ((signedSieveCutoff K Y).card:ℝ) ≤ C*Y^2 := by
  obtain ⟨C,hC,h⟩ := integralContent_count_le (K := K)
  refine ⟨C^2,by positivity,?_⟩
  intro Y hY
  let S := (signedSieveCutoff K Y)
  let P := S.image signedPositiveIdeal
  let N := S.image signedNegativeIdeal
  have hP : ∀ c ∈ P, (c.val.absNorm:ℝ) ≤ Y := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    have ha' := (mem_signedSieveCutoff Y a).mp ha
    rw [signedSieveNorm_ideal] at ha'
    exact (le_mul_of_one_le_right (zero_le_one.trans (excessNorm_one_le _)) (excessNorm_one_le _)).trans ha'
  have hN : ∀ c ∈ N, (c.val.absNorm:ℝ) ≤ Y := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    have ha' := (mem_signedSieveCutoff Y a).mp ha
    rw [signedSieveNorm_ideal] at ha'
    exact (le_mul_of_one_le_left (zero_le_one.trans (excessNorm_one_le _)) (excessNorm_one_le _)).trans ha'
  have hcard : S.card ≤ (P.product N).card := by
    apply Finset.card_le_card_of_injOn (fun a : LocalExponentList K => (signedPositiveIdeal a,signedNegativeIdeal a))
    · intro a ha
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha,Finset.mem_image_of_mem _ ha⟩
    · exact signedIdealPair_injective.injOn
  calc
    _ ≤ ((P.product N).card:ℝ) := by exact_mod_cast hcard
    _ = (P.card:ℝ)*N.card := by exact_mod_cast Finset.card_product P N
    _ ≤ (C*Y)*(C*Y) := mul_le_mul (h Y hY P hP) (h Y hY N hN) (by positivity) (by positivity)
    _ = _ := by ring

theorem signedSieveNorm_tail (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {r Y : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hY : 1 ≤ Y) :
    (∑' a : LocalExponentList K, if a ∈ signedSieveCutoff K Y then 0 else signedSieveWeight hC 0 a) ≤
      (∑' a : LocalExponentList K, signedSieveWeight hC r a)/Y^r := by
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hs := signedSieveWeight_summable hC hS hr hr'
  have hbound (a : LocalExponentList K) :
      (if a ∈ signedSieveCutoff K Y then 0 else signedSieveWeight hC 0 a) ≤
        signedSieveWeight hC r a/Y^r := by
    by_cases ha : a ∈ signedSieveCutoff K Y
    · rw [ite_eq_left ha]
      exact div_nonneg (signedSieveWeight_nonneg hC hS r a) (by positivity)
    · rw [ite_eq_right ha,signedSieveWeight_factor hC r a,le_div_iff₀ (Real.rpow_pos_of_pos hY0 _)]
      have hh : Y < signedSieveNorm a := lt_of_not_ge (fun h => ha ((mem_signedSieveCutoff Y a).mpr h))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hY0.le hh.le hr)
        (signedSieveWeight_nonneg hC hS 0 a)
  rw [← tsum_div_const]
  apply Summable.tsum_le_tsum hbound
  · exact Summable.of_nonneg_of_le (fun a => by split_ifs <;> simp [signedSieveWeight_nonneg hC hS]) hbound (hs.div_const _)
  · exact hs.div_const _

theorem signedSieveHaar_error (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    {r Y V : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hY : 1 ≤ Y) (hV : 0 ≤ V)
    (f : LocalExponentList K → ℝ) (hf : ∀ a, |f a| ≤ V*signedSieveWeight hC 0 a) :
    |(∑' a, f a) - ∑ a ∈ signedSieveCutoff K Y, f a| ≤
      V*(∑' a : LocalExponentList K, signedSieveWeight hC r a)/Y^r := by
  let S := signedSieveCutoff K Y
  have hsum : Summable f := Summable.of_abs <|
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hf
      ((signedSieveWeight_summable hC hS (by norm_num : (0:ℝ) ≤ 0) (by norm_num)).mul_left V)
  have hsplit : (∑ a ∈ S, f a) + (∑' a : LocalExponentList K, if a ∈ S then 0 else f a) = ∑' a, f a := by
    rw [sum_eq_tsum_indicator]
    have hs : Summable ((S : Set (LocalExponentList K)).indicator f) := summable_of_ne_finset_zero (s := S) (by
      intro a ha
      simp [ha])
    have ht : (fun a : LocalExponentList K => if a ∈ S then 0 else f a) =
        fun a => f a - (S : Set (LocalExponentList K)).indicator f a := by
      funext a
      by_cases ha : a ∈ S <;> simp [ha]
    rw [ht,← hs.tsum_add (hsum.sub hs)]
    apply tsum_congr
    intro a
    ring
  have he (a : LocalExponentList K) : |if a ∈ S then 0 else f a| ≤
      V*(if a ∈ S then 0 else signedSieveWeight hC 0 a) := by
    by_cases ha : a ∈ S <;> simp [ha,hf]
  have hs0 := signedSieveWeight_summable hC hS (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)<1)
  have hst : Summable (fun a : LocalExponentList K => V*(if a ∈ S then 0 else signedSieveWeight hC 0 a)) := by
    apply Summable.of_nonneg_of_le (fun a => mul_nonneg hV (by split_ifs <;> simp [signedSieveWeight_nonneg hC hS])) _ (hs0.mul_left V)
    intro a
    by_cases ha : a ∈ S
    · rw [ite_eq_left ha,mul_zero]
      exact mul_nonneg hV (signedSieveWeight_nonneg hC hS 0 a)
    · rw [ite_eq_right ha]
  have ha := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) he hst
  rw [← hsplit,add_sub_cancel_left]
  calc
    _ ≤ ∑' a : LocalExponentList K, |if a ∈ S then 0 else f a| := by
      simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm (show Summable (fun a : LocalExponentList K => ‖if a ∈ S then 0 else f a‖) by simpa only [Real.norm_eq_abs] using ha))
    _ ≤ ∑' a : LocalExponentList K, V*(if a ∈ S then 0 else signedSieveWeight hC 0 a) :=
      Summable.tsum_le_tsum he ha hst
    _ ≤ _ := by
      rw [tsum_mul_left,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (signedSieveNorm_tail hC hS hr hr' hY) hV

end SelmerRank
