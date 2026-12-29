import SelmerRank.QuarticActualSiegelDomain
import SelmerRank.QuarticArchWindowBounds
import SelmerRank.QuarticActualCuspPacking
import SelmerRank.QuarticMixedSection
import SelmerRank.QuarticLatticeDenominators
import SelmerRank.QuarticSectionBounds
import SelmerRank.QuarticArchResidueDiscrepancy

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Matrix.ProjGenLinGroup MulOpposite NumberField MeasureTheory
open scoped Classical NumberField nonZeroDivisors MatrixGroups Topology ENNReal Pointwise

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

local instance siegeCharZero (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

theorem quarticArchSplit_coeffs (r : ℝ) (hr : 0 < r) (f : QuarticArchSpace K)
    (v : InfinitePlace K) (i : Fin 5) :
    ‖((quarticArchSplit (K:=K) r • f) v).coeffs i‖ =
      ‖(f v).coeffs i‖ * (r^i.val/r^2) := by
  let t := (quarticNonzeroUnit (quarticArchReal v r))⁻¹
  have ht : ‖(t:v.Completion)‖=r⁻¹ := by
    unfold t
    rw [Units.val_inv_eq_inv_val,norm_inv,quarticNonzeroUnit_val
      ((map_ne_zero_iff (quarticArchReal v) (quarticArchReal v).injective).mpr hr.ne'),
      quarticArchReal_norm,abs_of_pos hr]
  change ‖(op (ProjGenLinGroup.mk (quarticUpperGL t 0)) • f v).coeffs i‖ = _
  rw [quarticProjective_smul_mk]
  change ‖((f v).transform !![(t:v.Completion),0;0,1]).coeffs i‖ = _
  rw [BinaryQuartic.transform_diagonal (f v) _ t.ne_zero]
  fin_cases i <;> simp [BinaryQuartic.coeffs,norm_mul,norm_pow,norm_div,ht] <;>
    field_simp <;> ring_nf <;> simp

theorem quarticArchSiegelBand_bound
    (Ω W : Set (QuarticArchGroup K)) (C : Subgroup (QuarticArchGroup K))
    (hc : IsCompact Ω) (hΩ : Ω ⊆ (quarticArchParabolic K : Set (QuarticArchGroup K)))
    (hC : IsCompact (C : Set (QuarticArchGroup K))) (hW : IsCompact W) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 1 ≤ r → ∀ g ∈ siegelBand Ω (quarticArchSplit r) C,
      ∀ w ∈ W, ∀ (f : QuarticArchSpace K) (D : ℝ), (∀ v i, ‖(f v).coeffs i‖ ≤ D) →
      ∀ v i, ‖((g • (w • f)) v).coeffs i‖ ≤ B*D*(r^i.val/r^2) := by
  let V := quarticArchParabolicContract '' (Ω ×ˢ Set.Icc 0 1)
  have hV : IsCompact V := (hc.prod isCompact_Icc).image_of_continuousOn
    (quarticArchParabolicContract_continuousOn.mono (fun _ h => ⟨hΩ h.1,h.2⟩))
  obtain ⟨B,hB,h⟩ := quarticArchCompact_action_bound _ ((hV.mul hC).mul hW)
  refine ⟨B,hB,?_⟩
  intro r hr g hg w hw f D hD v i
  obtain ⟨u,hu,k,hk,rfl⟩ := mem_siegelBand.mp hg
  let A := quarticArchSplit (K:=K) r
  have hA : A⁻¹ * u * A ∈ V := ⟨(u,r⁻¹),⟨hu,inv_nonneg.mpr (zero_le_one.trans hr),
    inv_le_one_of_one_le₀ hr⟩,quarticArchParabolicContract_eq u (hΩ hu) r hr⟩
  have hprod : A⁻¹ * u * A * k * w ∈ V * (C : Set (QuarticArchGroup K)) * W :=
    ⟨_,⟨_,hA,k,hk,rfl⟩,w,hw,rfl⟩
  have he : (u*A*k) • (w • f)=A • ((A⁻¹*u*A*k*w) • f) := by
    rw [←mul_smul,←mul_smul,show A*(A⁻¹*u*A*k*w)=u*A*k*w by group]
  rw [he,quarticArchSplit_coeffs r (zero_lt_one.trans_le hr)]
  exact mul_le_mul_of_nonneg_right (h _ hprod f D hD v i) (by positivity)

theorem quarticArchSiegelBody_bound
    (D : Finset ((PGL(Fin 2,K))ᵐᵒᵖ)) (Ω W : Set (QuarticArchGroup K)) (C : Subgroup (QuarticArchGroup K))
    (hc : IsCompact Ω) (hΩ : Ω ⊆ (quarticArchParabolic K : Set (QuarticArchGroup K)))
    (hC : IsCompact (C : Set (QuarticArchGroup K))) (hW : IsCompact W) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 1 ≤ T →
      ∀ g ∈ siegelBody (quarticSiegelTranslate (D:=D)) Ω quarticSiegelScale C T,
      ∀ w ∈ W, ∀ (f : QuarticArchSpace K) (R : ℝ), 0 ≤ R → (∀ v i, ‖(f v).coeffs i‖ ≤ R) →
      ∀ v i, ‖((g • (w • f)) v).coeffs i‖ ≤ B*R*T^2 := by
  obtain ⟨M,hM,h⟩ := quarticArchSiegelBand_bound Ω W C hc hΩ hC hW
  obtain ⟨N,hN,hn⟩ := quarticArchCompact_action_bound (Set.range (quarticSiegelTranslate (D:=D)))
    (Set.finite_range _).isCompact
  refine ⟨N*M,mul_pos hN hM,?_⟩
  intro T ht g hg w hw f R hR hD v i
  obtain ⟨δ,hδ⟩ := Set.mem_iUnion.mp hg
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hδ
  obtain ⟨a,ha,rfl⟩ := Set.mem_smul_set.mp hj
  let r := (2:ℝ)^j.val
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hbound (v : InfinitePlace K) (k : Fin 5) :
      ‖((a • (w • f)) v).coeffs k‖ ≤ M*R*T^2 := by
    apply (h r hr a ha w hw f R hD v k).trans
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply le_trans _ (pow_le_pow_left₀ (zero_le_one.trans hr) (show r ≤ T from j.property) 2)
    rw [div_le_iff₀ (by positivity),←pow_add]
    exact pow_le_pow_right₀ hr (by omega)
  change ‖(((quarticSiegelTranslate δ * a) • (w • f)) v).coeffs i‖ ≤ _
  rw [mul_smul]
  exact (hn _ (Set.mem_range_self δ) _ _ hbound v i).trans_eq (by ring)

end SelmerRank
end

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem quarticArchEmbedding_mixed_bound (f : BinaryQuartic K) (i : Fin 5) (R : ℝ)
    (h : ∀ v, ‖(quarticArchEmbedding f v).coeffs i‖ ≤ R) :
    ‖mixedEmbedding K (f.coeffs i)‖ ≤ R := by
  rw [norm_eq_sup'_normAtPlace]
  apply Finset.sup'_le
  intro v _
  rw [←QuarticPoint.archCompletionOfMixed_norm,QuarticPoint.archCompletionOfMixed_rational]
  have ht := h v
  fin_cases i <;> exact ht

theorem quarticRationalTransform_expansion {E : Type} [Field E] (G : Matrix (Fin 2) (Fin 2) E)
    (f : BinaryQuartic E) (i : Fin 5) :
    (f.transform G).coeffs i = ∑ j,
      ((BinaryQuartic.ofCoeffs (Pi.single j 1)).transform G).coeffs i * f.coeffs j := by
  fin_cases i <;>
    simp [Fin.sum_univ_succ,BinaryQuartic.coeffs,BinaryQuartic.ofCoeffs,
      BinaryQuartic.transform,BinaryQuartic.substitute,BinaryQuartic.scaleCoeffs] <;> ring

theorem quarticTransformedCoefficient_denominator (q : QuarticAdelicClass K)
    (G : GL (Fin 2) K) :
    ∃ a : Kˣ, ∀ (f : BinaryQuartic K),
      quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel f) →
      ∀ i : Fin 5, (a : K) * (f.transform G.val).coeffs i ∈
        (((1:IntegralContent K).val):NFFractionalIdeal K) := by
  obtain ⟨d,hd,h⟩ := quarticCoefficientIdeal_common_denominator q
  let T := fun p : Fin 5 × Fin 5 =>
    ((BinaryQuartic.ofCoeffs (Pi.single p.2 1)).transform G.val).coeffs p.1
  obtain ⟨e,he⟩ := IsLocalization.exist_integer_multiples_of_finite ((𝓞 K)⁰) T
  let ι := algebraMap (𝓞 K) K
  have hd' : ι d ≠ 0 := fun hd0 => hd (RingOfIntegers.coe_injective hd0)
  have he' : ι e.val ≠ 0 := fun he0 => nonZeroDivisors.ne_zero e.property (RingOfIntegers.coe_injective he0)
  let a := Units.mk0 (ι e.val * ι d) (mul_ne_zero he' hd')
  refine ⟨a,?_⟩
  intro f hf i
  have hf' := (quarticNormalizedVector_integral_iff q f.coeffs).mp
    ((quarticNormalizedBeta_integral_iff q f).mp hf)
  rw [quarticRationalTransform_expansion,Finset.mul_sum]
  apply Submodule.sum_mem
  intro j _
  obtain ⟨b,hb⟩ := h j (f.coeffs j) (hf' j)
  obtain ⟨c,hc⟩ := he (i,j)
  refine (FractionalIdeal.mem_coeIdeal _).mpr ⟨c*b,by simp,?_⟩
  change ι (c*b) = ι e.val * ι d * (T (i,j) * f.coeffs j)
  rw [Algebra.smul_def] at hc
  change ι c = ι e.val * T (i,j) at hc
  change ι b = ι d * f.coeffs j at hb
  rw [map_mul,hc,hb]
  ring

end SelmerRank
end

section
namespace SelmerRank
open QuarticPoint
variable {K : Type} [Field K] [NumberField K]

/-- The height cutoff Y and section scale U may differ. In the actual
shell Y = 2 N(a)^12 Z while the representative uses U = Z. -/
def QuarticArchWindowSupport (H Z : ℝ) (g : QuarticArchGroup K) (f : QuarticArchSpace K) : Prop :=
  ∃ (σ b : ArchSectionLabels K) (Y T U : ℝ), 0 < U ∧ U ≤ H*Z ∧ Y ≤ max 1 H*U ∧
    archWindowCut σ b Y T (archQuarticScale K U) (archActionMatrix g⁻¹)
      (quarticArchComplexCoefficients f)

theorem quarticArchWindowSupport_bound (H : ℝ) (hH : 0 < H) :
    ∃ R : ℝ, 0 < R ∧ ∀ Z : ℝ, 0 < Z → ∀ (g : QuarticArchGroup K) (f : QuarticArchSpace K),
      QuarticArchWindowSupport H Z g f →
      ∀ v i, ‖((g⁻¹ • f) v).coeffs i‖ ≤ R*archQuarticScale K Z := by
  obtain ⟨B,hB,h⟩ := archQuarticScale_bounds (K:=K)
  obtain ⟨A,hA,hw⟩ := quarticArchSmallWindowOrbit_bound (K:=K)
  let V := max 1 H
  have hV : 0 < V := zero_lt_one.trans_le (le_max_left _ _)
  let t := archQuarticScale K V
  have ht : 0 < t := archQuarticScale_pos K hV
  have hb := zero_lt_one.trans_le hB
  let C := B * max (t^2) (t^3)
  have hc : 0 < C := by unfold C; positivity
  have hsH := archQuarticScale_pos K hH
  refine ⟨A*(6*(1+2*C))*archQuarticScale K H,by positivity,?_⟩
  rintro Z hZ g f ⟨σ,b,Y,T,U,hU,hUZ,hYU,hf⟩ v i
  have hs := archQuarticScale_pos K hU
  obtain ⟨p,hp,hi⟩ := (archWindowCut_iff σ b Y T _ hs g f).mp hf
  have hp' : p ∈ archConductorCut (V*U) T := ⟨hp.1,hp.2.1.trans_le hYU,hp.2.2⟩
  have hcoef (w : InfinitePlace K) :
      ‖(archPairCurve p w).a₄‖ ≤ C*(archQuarticScale K U)^2 ∧
      ‖(archPairCurve p w).a₆‖ ≤ C*(archQuarticScale K U)^3 := by
    have he : archQuarticScale K (V*U) = t*archQuarticScale K U := Real.mul_rpow hV.le hU.le
    obtain ⟨hh,hk⟩ := h _ _ (mul_pos hV hU) p hp' w
    rw [he,mul_pow,←mul_assoc] at hh hk
    exact ⟨hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hb.le)
      (sq_nonneg _)),hk.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le) (pow_nonneg hs.le _))⟩
  let : ∀ w, (archPairCurve p w).IsElliptic :=
    archPairCurve_elliptic p (fun w => (hp.1.1 w).2.2)
  obtain ⟨j,_,_,hmem⟩ := hi
  have hD := uniformArchTuple_bound (archPairCurve p) _ hs C
    (fun w => (hcoef w).1) (fun w => (hcoef w).2) j
  have hscale : archQuarticScale K U ≤ archQuarticScale K H * archQuarticScale K Z := by
    rw [archQuarticScale,archQuarticScale,archQuarticScale,←Real.mul_rpow hH.le hZ.le]
    exact Real.rpow_le_rpow hU.le hUZ (by positivity)
  apply (hw _ _ hD _ hmem v i).trans
  apply le_trans _ (show A*(6*(1+2*C))*(archQuarticScale K H*archQuarticScale K Z) =
    A*(6*(1+2*C))*archQuarticScale K H*archQuarticScale K Z by ring).le
  exact (show _ = A*(6*(1+2*C))*archQuarticScale K U by ring).le.trans
    (mul_le_mul_of_nonneg_left hscale (by positivity))

def quarticSiegelCutoff (K : Type) [Field K] [NumberField K] (Z ρ : ℝ) : ℝ :=
  Z^(ρ/(4*(Module.finrank ℚ K:ℝ)))

theorem quarticSiegelCutoff_ge_one {Z ρ : ℝ} (hZ : 1 ≤ Z) (hρ : 0 ≤ ρ) :
    1 ≤ quarticSiegelCutoff K Z ρ :=
  Real.one_le_rpow hZ (by positivity)

theorem quarticSiegelCutoff_scale {Z : ℝ} (hZ : 0 < Z) (ρ : ℝ) :
    archQuarticScale K Z*(quarticSiegelCutoff K Z ρ)^2 = Z^(quarticBoxExponent K (ρ/2)) := by
  rw [archQuarticScale,quarticSiegelCutoff,←Real.rpow_mul_natCast hZ.le,←Real.rpow_add hZ,quarticBoxExponent]
  have hn : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
  congr 1
  push_cast
  field_simp
  ring

theorem quarticArchSiegelBody_mixed_box
    (D : Finset ((PGL(Fin 2,K))ᵐᵒᵖ)) (Ω : Set (QuarticArchGroup K)) (C : Subgroup (QuarticArchGroup K))
    (hc : IsCompact Ω) (hΩ : Ω ⊆ (quarticArchParabolic K : Set (QuarticArchGroup K)))
    (hC : IsCompact (C : Set (QuarticArchGroup K))) (H : ℝ) (hH : 0 < H) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ Z ρ : ℝ, 1 ≤ Z → 0 ≤ ρ →
      ∀ g ∈ siegelBody (quarticSiegelTranslate (D:=D)) Ω quarticSiegelScale C (quarticSiegelCutoff K Z ρ),
      ∀ y : Fin 5 → mixedSpace K, QuarticArchWindowSupport H Z g (archQuarticOfMixed y) →
      ∀ i, ‖y i‖ ≤ B * Z^(quarticBoxExponent K (ρ/2)) := by
  obtain ⟨B,hB,h⟩ := quarticArchSiegelBody_bound D Ω {1} C hc hΩ hC isCompact_singleton
  obtain ⟨R,hR,hr⟩ := quarticArchWindowSupport_bound (K:=K) H hH
  refine ⟨max 1 (B*R),le_max_left _ _,?_⟩
  intro Z ρ hZ hρ g hg y hy i
  have hz := zero_lt_one.trans_le hZ
  have Hs := archQuarticScale_pos K hz
  have hbox := h _ (quarticSiegelCutoff_ge_one (K:=K) hZ hρ) g hg 1 rfl (g⁻¹ • archQuarticOfMixed y)
    (R*archQuarticScale K Z) (by positivity) (hr Z hz g _ hy)
  rw [norm_eq_sup'_normAtPlace]
  apply Finset.sup'_le
  intro v _
  have hv := hbox v i
  rw [one_smul,smul_inv_smul,archQuarticOfMixed,BinaryQuartic.coeffs_ofCoeffs,
    archCompletionOfMixed_norm,←mul_assoc,mul_assoc (B*R),quarticSiegelCutoff_scale hz] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end SelmerRank
end
