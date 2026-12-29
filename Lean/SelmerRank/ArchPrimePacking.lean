import SelmerRank.ArchLatticeFamily
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.NumberTheory.NumberField.Norm

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set Module Metric
open scoped NumberField Classical ENNReal Topology Function

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem archNorm_le_sup_pow (x : mixedSpace K) :
    mixedEmbedding.norm x ≤ ‖x‖^(Module.finrank ℚ K) := by
  rw [mixedEmbedding.norm_apply]
  calc
    _ ≤ ∏ v : InfinitePlace K, ‖x‖^v.mult := by
      apply Finset.prod_le_prod₀ (fun v _ => pow_nonneg (normAtPlace_nonneg _ _) _)
      intro v _
      apply pow_le_pow_left₀ (normAtPlace_nonneg v x) _ _
      rw [norm_eq_sup'_normAtPlace]
      exact Finset.le_sup' (fun w : InfinitePlace K => normAtPlace w x) (Finset.mem_univ v)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]

theorem primeIntegral_norm_lower (v : FinitePrime K) (x : K)
    (hx : x ∈ (v.asIdeal:NFFractionalIdeal K)) (hx0 : x ≠ 0) :
    primeNorm v^(1/(Module.finrank ℚ K:ℝ)) ≤ ‖mixedEmbedding K x‖ := by
  obtain ⟨y,hy,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
  have hy0 : y ≠ 0 := fun h => hx0 (by simp [h])
  have hn : Algebra.norm ℤ y ≠ 0 := (Algebra.norm_eq_zero_iff).not.mpr hy0
  have hd := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Ideal.absNorm_dvd_norm_of_mem hy))
  have hnorm : primeNorm v ≤ mixedEmbedding.norm (mixedEmbedding K (algebraMap (𝓞 K) K y)) := by
    rw [mixedEmbedding.norm_eq_norm,← Algebra.coe_norm_int,Rat.cast_abs,Rat.cast_intCast,← Int.cast_abs,← Nat.cast_natAbs]
    unfold primeNorm
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd
  have h := hnorm.trans (archNorm_le_sup_pow (mixedEmbedding K (algebraMap (𝓞 K) K y)))
  have hN : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have hpow := Real.rpow_le_rpow (primeNorm_pos v).le h (by positivity : 0 ≤ 1/(Module.finrank ℚ K:ℝ))
  rw [← Real.rpow_natCast_mul (norm_nonneg _),show (Module.finrank ℚ K:ℝ)*(1/(Module.finrank ℚ K:ℝ)) = 1 by field_simp,Real.rpow_one] at hpow
  exact hpow

omit [NumberField K] in
theorem normPacking_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : Finset E) (R d : ℝ) (hd : 0 < d) (hR : d ≤ R)
    (hbox : ∀ x ∈ T, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → d ≤ ‖x-y‖) :
    (T.card:ℝ) ≤ (3*R/d)^(Module.finrank ℝ E) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ := d/2
  let ρ := R+δ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  let A := ⋃ x ∈ T, Metric.ball x δ
  have hD : Set.Pairwise (T : Set E) (Disjoint on fun x => Metric.ball x δ) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    rw [dist_eq_norm,show δ+δ=d by dsimp [δ]; ring]
    exact hsep x hx y hy hxy
  have hsub : A ⊆ Metric.ball (0:E) ρ := by
    apply iUnion₂_subset
    intro x hx
    apply ball_subset_ball'
    rw [dist_zero_right]
    dsimp [ρ]; linarith [hbox x hx]
  have hvol : (T.card:ℝ≥0∞)*ENNReal.ofReal (δ^(Module.finrank ℝ E))*μ (Metric.ball 0 1) ≤
      ENNReal.ofReal (ρ^(Module.finrank ℝ E))*μ (Metric.ball 0 1) := by
    calc
      _ = μ A := by
        rw [show A = ⋃ x ∈ T, Metric.ball x δ from rfl,measure_biUnion_finset hD (fun _ _ => measurableSet_ball)]
        simp only [μ.addHaar_ball_of_pos _ hδ,Finset.sum_const,nsmul_eq_mul,mul_assoc]
      _ ≤ μ (Metric.ball (0:E) ρ) := measure_mono hsub
      _ = _ := μ.addHaar_ball_of_pos _ hρ
  have hh := (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne).mp hvol
  have hh' := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ.le _) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (pow_nonneg hδ.le _)] at hh'
  calc
    _ ≤ ρ^(Module.finrank ℝ E)/δ^(Module.finrank ℝ E) :=
      (le_div_iff₀ (pow_pos hδ _)).mpr hh'
    _ = (ρ/δ)^(Module.finrank ℝ E) := by exact (div_pow ρ δ _).symm
    _ ≤ _ := by
      apply pow_le_pow_left₀ (div_nonneg hρ.le hδ.le)
      rw [div_le_div_iff₀ hδ hd]
      dsimp [ρ,δ]
      nlinarith

theorem primeIntegral_packing (v : FinitePrime K) (T : Finset K) (R : ℝ) (hR0 : 0 ≤ R)
    (hT : ∀ x ∈ T, x ≠ 0 ∧ x ∈ (v.asIdeal:NFFractionalIdeal K) ∧ ‖mixedEmbedding K x‖ ≤ R) :
    (T.card:ℝ) ≤ (3*R)^(Module.finrank ℚ K)/primeNorm v := by
  let d := primeNorm v^(1/(Module.finrank ℚ K:ℝ))
  have hd : 0 < d := Real.rpow_pos_of_pos (primeNorm_pos v) _
  have hN : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
  by_cases hnon : T.Nonempty
  · obtain ⟨x,hx⟩ := hnon
    have hR := (primeIntegral_norm_lower v x (hT x hx).2.1 (hT x hx).1).trans (hT x hx).2.2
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
      exact primeIntegral_norm_lower v (u-w) (((v.asIdeal:NFFractionalIdeal K):Submodule (𝓞 K) K).sub_mem
        (hT u hu).2.1 (hT w hw).2.1) (sub_ne_zero.mpr fun h => hxy (congrArg (mixedEmbedding K) h))
    have hh := normPacking_bound S R d hd hR hs hsep
    rw [Finset.card_image_of_injective _ (mixedEmbedding_injective K),mixedEmbedding.finrank,div_pow] at hh
    have he : d^(Module.finrank ℚ K) = primeNorm v := by
      unfold d
      rw [← Real.rpow_mul_natCast (primeNorm_pos v).le,
        show (1/(Module.finrank ℚ K:ℝ))*(Module.finrank ℚ K:ℝ) = 1 by field_simp,Real.rpow_one]
    rwa [he] at hh
  · rw [Finset.not_nonempty_iff_eq_empty.mp hnon,Finset.card_empty,Nat.cast_zero]
    exact div_nonneg (pow_nonneg (by positivity) _) (primeNorm_pos v).le

end SelmerRank
