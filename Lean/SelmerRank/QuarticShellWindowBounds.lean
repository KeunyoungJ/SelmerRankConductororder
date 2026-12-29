import SelmerRank.QuarticShellWindow

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open WeierstrassCurve NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Set
open scoped Classical NumberField BigOperators

namespace SelmerRank.QuarticPoint
variable {K : Type} [Field K] [NumberField K]

theorem quarticShellSlice_scale (a : IntegralContent K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : ℝ), 0 < Z → ∀ p, quarticShellSlice a Z p →
      ∀ v, ‖(archPairCurve p v).a₄‖ ≤ C*(archQuarticScale K Z)^2 ∧
           ‖(archPairCurve p v).a₆‖ ≤ C*(archQuarticScale K Z)^3 := by
  obtain ⟨B,hB,h⟩ := archQuarticScale_bounds (K:=K)
  let U := (excessNorm a)^12*2
  have ha := zero_lt_one.trans_le (excessNorm_one_le a)
  have hu : 0 < U := by unfold U; positivity
  let t := archQuarticScale K U
  have ht : 0 < t := archQuarticScale_pos K hu
  have hb := zero_lt_one.trans_le hB
  refine ⟨B * max (t^2) (t^3),by positivity,?_⟩
  intro Z hZ p hp v
  have he : archQuarticScale K (U*Z) = t*archQuarticScale K Z :=
    Real.mul_rpow hu.le hZ.le
  have hp' : p ∈ archConductorCut (U*Z) (archPairHeight p*archRatio p+1) := by
    refine ⟨hp.1,?_,by linarith⟩
    unfold U
    rw [mul_assoc]
    exact hp.2.2
  obtain ⟨hh,hk⟩ := h _ _ (mul_pos hu hZ) p hp' v
  rw [he,mul_pow,←mul_assoc] at hh hk
  exact ⟨hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hb.le)
      (sq_nonneg _)),hk.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le)
        (pow_nonneg (archQuarticScale_pos K hZ).le _))⟩

/-- This single operator coefficient bound is the point of contact with a varying
torus cutoff. For a compact set of g one may take ρ = 0. -/
def quarticArchGrowth (g : QuarticArchGroup K) (B Z ρ : ℝ) : Prop :=
  ‖quarticArchWindowBasisImage g‖ ≤ B*Z^(ρ/(Module.finrank ℚ K:ℝ))

theorem quarticArchGrowth_compact (G : Set (QuarticArchGroup K)) (hG : IsCompact G) :
    ∃ B : ℝ, 0 < B ∧ ∀ g ∈ G, ∀ Z, quarticArchGrowth g B Z 0 := by
  obtain ⟨B,hB⟩ := hG.exists_bound_of_continuousOn quarticArchWindowBasisImage_continuous.continuousOn
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro g hg Z
  rw [quarticArchGrowth,zero_div,Real.rpow_zero,mul_one]
  exact (hB g hg).trans (le_max_right _ _)

theorem quarticArchGrowth.apply {g : QuarticArchGroup K} {B Z ρ : ℝ} (hg : quarticArchGrowth g B Z ρ)
    (r : QuarticArchSpace K) (D : ℝ) (hr : ∀ v i, ‖(r v).coeffs i‖ ≤ D) (v : InfinitePlace K)
    (i : Fin 5) : ‖((g • r) v).coeffs i‖ ≤ 5*(B*Z^(ρ/(Module.finrank ℚ K:ℝ)))*D := by
  have hh := (norm_nonneg _).trans hg
  rw [quarticArchWindowBasisImage_action]
  calc
    _ ≤ ∑ j, ‖quarticArchWindowBasisImage g v j i*(r v).coeffs j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 5, (B*Z^(ρ/(Module.finrank ℚ K:ℝ)))*D := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      refine mul_le_mul ?_ (hr v j) (norm_nonneg _) hh
      exact (norm_le_pi_norm (quarticArchWindowBasisImage g v j) i).trans
        ((norm_le_pi_norm (quarticArchWindowBasisImage g v) j).trans
          ((norm_le_pi_norm (quarticArchWindowBasisImage g) v).trans hg))
    _ = _ := by simp [mul_assoc]

theorem quarticBoxExponent_scale (K : Type) [Field K] [NumberField K] {Z : ℝ}
    (hZ : 0 < Z) (ρ : ℝ) :
    Z^(quarticBoxExponent K ρ) = Z^(ρ/(Module.finrank ℚ K:ℝ))*archQuarticScale K Z := by
  rw [quarticBoxExponent,archQuarticScale,←Real.rpow_add hZ]
  congr 1
  ring

variable {P D : Type}

/-- A box for arbitrary auxiliary domains Ω. Constants are independent of all
finite residues, sign labels, parameters t, Z, ρ and g satisfying the growth bound. -/
theorem quarticShellWindow_box (a : IntegralContent K) (B : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (Ω : (P × ArchPair K) × D → Prop) (σ b : ArchSectionLabels K)
      (Z : ℝ) (hZ : 0 < Z) (g : QuarticArchGroup K) (ρ : ℝ), quarticArchGrowth g B Z ρ →
      ∀ (t : P) (y : ArchQuarticMixed K), y ∈ quarticShellWindow Ω σ b a Z hZ g t →
      ∀ i, ‖y i‖ ≤ R*Z^(quarticBoxExponent K ρ) := by
  obtain ⟨C,hC,hb⟩ := quarticShellSlice_scale a
  obtain ⟨A,hA,hw⟩ := quarticArchSmallWindowOrbit_bound (K:=K)
  let R := 5*B*A*(6*(1+2*C))
  refine ⟨max 1 R,le_max_left _ _,?_⟩
  intro Ω σ b Z hZ g ρ hg t y hy i
  obtain ⟨p,hp,_,c,_,_,h⟩ := hy
  let : ∀ v, (archPairCurve p v).IsElliptic :=
    archPairCurve_elliptic p (fun v => (hp.1.1 v).2.2)
  let s := archQuarticScale K Z
  have hs : 0 < s := archQuarticScale_pos K hZ
  have hD := uniformArchTuple_bound (archPairCurve p) s hs C
    (fun v => (hb Z hZ p hp v).1) (fun v => (hb Z hZ p hp v).2) c
  have hu := hg.apply (g⁻¹ • archQuarticOfMixed y) _ (hw _ _ hD _ h)
  rw [smul_inv_smul] at hu
  rw [norm_eq_sup'_normAtPlace]
  apply Finset.sup'_le
  intro v _
  have hx := hu v i
  simp only [archQuarticOfMixed,BinaryQuartic.coeffs_ofCoeffs,archCompletionOfMixed_norm] at hx
  apply hx.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 R) (Real.rpow_nonneg hZ.le _))
  rw [quarticBoxExponent_scale K hZ]
  exact le_of_eq (by unfold R s; ring)

end SelmerRank.QuarticPoint
