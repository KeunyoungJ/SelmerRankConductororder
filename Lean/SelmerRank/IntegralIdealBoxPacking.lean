import SelmerRank.IntegralBoxPacking
import SelmerRank.FractionalCRT
import SelmerRank.LocalIdealSeries

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set Module Metric
open scoped Classical NumberField ENNReal Topology BigOperators nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Packing for every integral-ideal congruence class. The norm lower
bound is applied to the difference of two distinct points. -/
theorem integralIdealResidue_packing (I : NonzeroIntegralIdeal K) (S : Finset (𝓞 K)) (B : ℝ)
    (hB : 0≤B) (hS : ∀ x∈S,x∈integralArchBox B)
    (hres : ∀ x∈S,∀ y∈S,x-y∈I.val) :
    (S.card:ℝ)≤(3:ℝ)^(Module.finrank ℚ K)*(B^(Module.finrank ℚ K)/I.val.absNorm+1) := by
  let c : IntegralContent K := ⟨I.val,mem_nonZeroDivisors_iff_ne_zero.mpr I.property⟩
  let d := excessNorm c^(1/(Module.finrank ℚ K:ℝ))
  let T := S.image (integerArchEmbedding K)
  have hN : 0<excessNorm c := zero_lt_one.trans_le (excessNorm_one_le c)
  have hd : 0<d := Real.rpow_pos_of_pos hN _
  have hbox : ∀ x∈T,‖x‖≤max B d := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (hS y hy).trans (le_max_left _ _)
  have hsep : ∀ x∈T,∀ y∈T,x≠y→d≤‖x-y‖ := by
    intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    rw [← map_sub]
    exact idealIntegral_norm_lower c (algebraMap (𝓞 K) K (a-b))
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨a-b,hres a ha b hb,rfl⟩)
      (fun h=>hxy (congrArg (integerArchEmbedding K) (sub_eq_zero.mp
        (FaithfulSMul.algebraMap_injective (𝓞 K) K (h.trans (map_zero _).symm)))))
  have hh := normPacking_bound T (max B d) d hd (le_max_right _ _) hbox hsep
  rw [Finset.card_image_of_injective _ integerArchEmbedding_injective,mixedEmbedding.finrank,div_pow,mul_pow] at hh
  have hpow : d^(Module.finrank ℚ K)=excessNorm c := by
    unfold d
    rw [← Real.rpow_mul_natCast hN.le,
      show (1/(Module.finrank ℚ K:ℝ))*Module.finrank ℚ K=1 by
        field_simp [show (Module.finrank ℚ K:ℝ)≠0 by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'],
      Real.rpow_one]
  rw [hpow] at hh
  refine hh.trans ?_
  change _≤3^Module.finrank ℚ K*(B^Module.finrank ℚ K/excessNorm c+1)
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hb : B≤d
  · rw [max_eq_right hb,hpow,div_self hN.ne']
    exact le_add_of_nonneg_left (div_nonneg (pow_nonneg hB _) hN.le)
  · rw [max_eq_left (le_of_not_ge hb)]
    exact le_add_of_nonneg_right zero_le_one

theorem integralIdealResidue_packing_small (I : NonzeroIntegralIdeal K) (S : Finset (𝓞 K))
    (B : ℝ) (hB : 0≤B) (hI : (I.val.absNorm:ℝ)≤B^(Module.finrank ℚ K))
    (hS : ∀ x∈S,x∈integralArchBox B) (hres : ∀ x∈S,∀ y∈S,x-y∈I.val) :
    (S.card:ℝ)≤(2*3^(Module.finrank ℚ K))*(B^(Module.finrank ℚ K)/I.val.absNorm) := by
  have hN : 0<(I.val.absNorm:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr I.property)
  refine (integralIdealResidue_packing I S B hB hS hres).trans ?_
  have hh : 1≤B^(Module.finrank ℚ K)/(I.val.absNorm:ℝ) := (le_div_iff₀ hN).mpr (by simpa)
  calc
    _ ≤ (3:ℝ)^(Module.finrank ℚ K)*(B^(Module.finrank ℚ K)/I.val.absNorm+
        B^(Module.finrank ℚ K)/I.val.absNorm) := by gcongr
    _ = _ := by ring

end SelmerRank
