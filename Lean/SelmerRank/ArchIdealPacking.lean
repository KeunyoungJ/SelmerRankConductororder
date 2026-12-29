import SelmerRank.ArchPrimePacking
import SelmerRank.RawPairRegion

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set Module Metric
open scoped NumberField Classical ENNReal Topology Function
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem idealIntegral_norm_lower (I : IntegralContent K) (x : K)
    (hx : x ∈ (I.val:NFFractionalIdeal K)) (hx0 : x ≠ 0) :
    excessNorm I^(1/(Module.finrank ℚ K:ℝ)) ≤ ‖mixedEmbedding K x‖ := by
  obtain ⟨y,hy,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
  have hy0 : y ≠ 0 := fun h => hx0 (by simp [h])
  have hn : Algebra.norm ℤ y ≠ 0 := (Algebra.norm_eq_zero_iff).not.mpr hy0
  have hd := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Ideal.absNorm_dvd_norm_of_mem hy))
  have hnorm : excessNorm I ≤ mixedEmbedding.norm (mixedEmbedding K (algebraMap (𝓞 K) K y)) := by
    rw [mixedEmbedding.norm_eq_norm,← Algebra.coe_norm_int,Rat.cast_abs,Rat.cast_intCast,← Int.cast_abs,← Nat.cast_natAbs]
    unfold excessNorm
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd
  have h := hnorm.trans (archNorm_le_sup_pow (mixedEmbedding K (algebraMap (𝓞 K) K y)))
  have hN : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have hpow := Real.rpow_le_rpow ((zero_lt_one.trans_le (excessNorm_one_le I))).le h (by positivity : 0 ≤ 1/(Module.finrank ℚ K:ℝ))
  rw [← Real.rpow_natCast_mul (norm_nonneg _),show (Module.finrank ℚ K:ℝ)*(1/(Module.finrank ℚ K:ℝ)) = 1 by field_simp,Real.rpow_one] at hpow
  exact hpow


theorem idealIntegral_packing (I : IntegralContent K) (T : Finset K) (R : ℝ) (hR0 : 0 ≤ R)
    (hT : ∀ x ∈ T, x ≠ 0 ∧ x ∈ (I.val:NFFractionalIdeal K) ∧ ‖mixedEmbedding K x‖ ≤ R) :
    (T.card:ℝ) ≤ (3*R)^(Module.finrank ℚ K)/excessNorm I := by
  let d := excessNorm I^(1/(Module.finrank ℚ K:ℝ))
  have hd : 0 < d := Real.rpow_pos_of_pos ((zero_lt_one.trans_le (excessNorm_one_le I))) _
  have hN : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
  by_cases hnon : T.Nonempty
  · obtain ⟨x,hx⟩ := hnon
    have hR := (idealIntegral_norm_lower I x (hT x hx).2.1 (hT x hx).1).trans (hT x hx).2.2
    let S := T.image (mixedEmbedding K)
    have hs : ∀ y ∈ S, ‖y‖ ≤ R := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact (hT x hx).2.2
    have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ ‖x-y‖ := by
      intro x hx y hy hxy
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
      rw [← map_sub]
      exact idealIntegral_norm_lower I (u-w) (((I.val:NFFractionalIdeal K):Submodule (𝓞 K) K).sub_mem
        (hT u hu).2.1 (hT w hw).2.1) (sub_ne_zero.mpr fun h => hxy (congrArg (mixedEmbedding K) h))
    have hh := normPacking_bound S R d hd hR hs hsep
    rw [Finset.card_image_of_injective _ (mixedEmbedding_injective K),mixedEmbedding.finrank,div_pow] at hh
    have he : d^(Module.finrank ℚ K) = excessNorm I := by
      unfold d
      rw [← Real.rpow_mul_natCast ((zero_lt_one.trans_le (excessNorm_one_le I))).le,
        show (1/(Module.finrank ℚ K:ℝ))*(Module.finrank ℚ K:ℝ) = 1 by field_simp,Real.rpow_one]
    rwa [he] at hh
  · rw [Finset.not_nonempty_iff_eq_empty.mp hnon,Finset.card_empty,Nat.cast_zero]
    exact div_nonneg (pow_nonneg (by positivity) _) ((zero_lt_one.trans_le (excessNorm_one_le I))).le


end SelmerRank
