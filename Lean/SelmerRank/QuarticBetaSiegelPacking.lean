import SelmerRank.QuarticSiegelCoefficientBounds

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Matrix.ProjGenLinGroup MulOpposite NumberField MeasureTheory
open scoped Classical NumberField nonZeroDivisors MatrixGroups Topology ENNReal Pointwise

section
namespace SelmerRank
open QuarticPoint
variable {K : Type} [Field K] [NumberField K]

theorem quarticBetaSiegelBand_count (q : QuarticAdelicClass K)
    (δ : (PGL(Fin 2,K))ᵐᵒᵖ) (Ω : Set (QuarticArchGroup K)) (C : Subgroup (QuarticArchGroup K))
    (hc : IsCompact Ω) (hΩ : Ω ⊆ (quarticArchParabolic K : Set (QuarticArchGroup K)))
    (hC : IsCompact (C : Set (QuarticArchGroup K))) (H : ℝ) (hH : 0 < H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Z r : ℝ, 0 < Z → 1 ≤ r →
      ∀ g ∈ siegelBand Ω (quarticArchSplit r) C, ∀ S : Finset (BinaryQuartic K),
      (∀ f ∈ S, quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel f) ∧
        ¬ f.projectiveRoots.Nonempty) →
      (∀ f ∈ S, QuarticArchWindowSupport H Z (quarticRationalArchMap δ * g) (quarticArchEmbedding f)) →
        (S.card:ℝ) ≤ M * Z^(5/6:ℝ) := by
  obtain ⟨G,hG⟩ := ProjGenLinGroup.mk_surjective (δ⁻¹).unop
  have he : op (ProjGenLinGroup.mk G) = δ⁻¹ := unop_injective hG
  obtain ⟨a,ha⟩ := quarticTransformedCoefficient_denominator q G
  obtain ⟨B,hB,h⟩ := quarticArchSiegelBand_bound Ω {1} C hc hΩ hC isCompact_singleton
  obtain ⟨R,hR,hr⟩ := quarticArchWindowSupport_bound (K:=K) H hH
  let A := max 1 (‖mixedEmbedding K (a:K)‖*(B*R))
  have hA : 1 ≤ A := le_max_left _ _
  let c := -(Module.finrank ℚ K:ℝ) * Real.log A
  have hcn : c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simp) (Real.log_nonneg hA)
  refine ⟨(cuspCoordinateConstant K c)^5,
    pow_nonneg (zero_le_one.trans (cuspCoordinateConstant_one_le c hcn)) _,?_⟩
  intro Z r hZ hr' g hg S hS hW
  apply quarticCuspPacking S G (fun _ => 1) (fun _ => a) Z r A hZ hr' hA (fun f hf => (hS f hf).2)
  intro f hf i
  refine ⟨ha f (hS f hf).1 i,?_⟩
  let u := quarticRationalArchMap δ
  let y := quarticArchEmbedding f
  have hpoint : g • ((1:QuarticArchGroup K) • ((u*g)⁻¹ • y)) = quarticArchEmbedding (f.transform G.val) := by
    rw [one_smul,←mul_smul,_root_.mul_inv_rev,←mul_assoc,mul_inv_cancel,one_mul,
      ←quarticProjective_smul_mk,he,quarticRationalArchMap_smul,map_inv]
  have hscale := archQuarticScale_pos K hZ
  have hb (v : InfinitePlace K) :
      ‖(quarticArchEmbedding (f.transform G.val) v).coeffs i‖ ≤
        B*(R*archQuarticScale K Z)*(r^i.val/r^2) := by
    rw [←hpoint]
    exact h r hr' g hg 1 rfl ((u*g)⁻¹ • y) _ (by
      exact hr Z hZ (u*g) y (hW f hf)) v i
  have hm := quarticArchEmbedding_mixed_bound (f.transform G.val) i _ hb
  change ‖mixedEmbedding K ((a:K)*(f.transform G.val).coeffs i)‖ ≤
    A*archQuarticScale K Z*(r^i.val/r^2)
  rw [map_mul]
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans
  calc
    _ = ‖mixedEmbedding K (a:K)‖*(B*R)*archQuarticScale K Z*(r^i.val/r^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hscale.le) (by positivity)

theorem quarticBetaSiegel_count (q : QuarticAdelicClass K)
    (D : Finset ((PGL(Fin 2,K))ᵐᵒᵖ)) (Ω : Set (QuarticArchGroup K)) (C : Subgroup (QuarticArchGroup K))
    (hc : IsCompact Ω) (hΩ : Ω ⊆ (quarticArchParabolic K : Set (QuarticArchGroup K)))
    (hC : IsCompact (C : Set (QuarticArchGroup K))) (H : ℝ) (hH : 0 < H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Z : ℝ, 0 < Z →
      ∀ g ∈ siegelBandUnion (quarticSiegelTranslate (D:=D)) Ω quarticSiegelScale C 0,
      ∀ S : Finset (BinaryQuartic K),
      (∀ f ∈ S, quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel f) ∧
        ¬ f.projectiveRoots.Nonempty) →
      (∀ f ∈ S, QuarticArchWindowSupport H Z g (quarticArchEmbedding f)) →
        (S.card:ℝ) ≤ M * Z^(5/6:ℝ) := by
  choose M hM h using fun δ : D => quarticBetaSiegelBand_count q δ.val Ω C hc hΩ hC H hH
  refine ⟨∑ d, M d,Finset.sum_nonneg (fun d _ => hM d),?_⟩
  intro Z hZ g hg S hS hW
  obtain ⟨δ,hδ⟩ := Set.mem_iUnion.mp hg
  obtain ⟨x,hx,rfl⟩ := Set.mem_smul_set.mp hδ
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
  apply (h δ Z (2^(0+j)) hZ (one_le_pow₀ (by norm_num)) x hj S hS hW).trans
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun d _ => hM d) (Finset.mem_univ δ))
    (by positivity)

end SelmerRank
end
