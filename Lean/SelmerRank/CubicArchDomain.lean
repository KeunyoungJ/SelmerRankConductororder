import SelmerRank.CubicArchReduction

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical NumberField MatrixGroups ENNReal Pointwise

namespace SelmerRank
open CubicSiegel
variable {K : Type} [Field K] [NumberField K]

/-- Martin Orr, Height bounds and the Siegel property, Algebra & Number
Theory 12 (2018), 455–478, Sections 2B and 2D, Theorem 2.2, pp. 459–461.
https://msp.org/ant/2018/12-2/ant-v12-n2-p09-s.pdf#page=8

Specialization to Res_{K/ℚ} PGL₃, in the opposite convention via transpose.
The integral group is the stabilizer of the matrix order in the rational
representation g ↦ Ad(g.unop⁻¹), proved in cubicAdjointIntegralGroup_stabilizer
and cubicAdjointMatrixOrder_eq_span.
Take the lower triangular minimal parabolic, positive common diagonal
diag(1,r,r*s) and projective orthogonal/unitary compact subgroup. The positive
simple roots are r and s. The compact
factor Ω in U(ℝ) M(ℝ)⁺ lies in the parabolic and includes the bounded
relative diagonal coordinates. At a complex place a lift of
an element of the maximal compact subgroup is a scalar multiple of a unitary
matrix, so each row and column have the same squared norm, as over ℝ.
Only the finite rational translate covering and these properties are used. -/
def CubicOrrSiegelCoverInput (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ (D : Finset ((PGL(Fin 3,K))ᵐᵒᵖ)) (Ω : Set (CubicArchGroup K))
    (C : Subgroup (CubicArchGroup K)) (t : ℝ),
    IsCompact Ω ∧ Ω ⊆ (parabolic K : Set (CubicArchGroup K)) ∧
    IsCompact (C : Set (CubicArchGroup K)) ∧ CompactRows C ∧ 0 < t ∧
    ∀ x : CubicArchGroup K, ∃ γ ∈ cubicAdjointIntegralGroup K, ∃ δ ∈ D, ∃ w ∈ Ω, ∃ r ≥ t, ∃ s ≥ t,
      ∃ k ∈ C, x = cubicRationalArchMap γ * (cubicRationalArchMap δ * (w * splitArch r s * k))

theorem cubicBetaArchGroup_siegel_cover (hO : CubicOrrSiegelCoverInput K) (q : CubicFiniteAdeles K) :
    ∃ (D : Finset ((PGL(Fin 3,K))ᵐᵒᵖ)) (Ω : Set (CubicArchGroup K))
      (C : Subgroup (CubicArchGroup K)) (t : ℝ),
      IsCompact Ω ∧ Ω ⊆ (parabolic K : Set (CubicArchGroup K)) ∧
      IsCompact (C : Set (CubicArchGroup K)) ∧ CompactRows C ∧ 0 < t ∧
      ∀ x : CubicArchGroup K, ∃ (γ : cubicBetaArchGroup q) (δ : D) (w : CubicArchGroup K),
        w ∈ Ω ∧ ∃ r ≥ t, ∃ s ≥ t, ∃ k ∈ C, γ.val * x = cubicRationalArchMap δ.val * (w * splitArch r s * k) := by
  obtain ⟨D,Ω,C,t,hc,hΩ,hC,hcol,ht,hcov⟩ := hO
  obtain ⟨T,hT⟩ := cubicBetaGroup_finite_cosets q
  refine ⟨T * D,Ω,C,t,hc,hΩ,hC,hcol,ht,?_⟩
  intro x
  obtain ⟨γ,hγ,δ,hδ,w,hw,r,hr,s,hs,k,hk,hx⟩ := hcov x
  obtain ⟨d,hd,hg⟩ := hT γ hγ
  let g := (γ*d⁻¹)⁻¹
  have hm : cubicRationalArchMap g ∈ cubicBetaArchGroup q :=
    ⟨g,(cubicBetaGroup q).inv_mem hg,rfl⟩
  refine ⟨⟨_,hm⟩,⟨d*δ,Finset.mul_mem_mul hd hδ⟩,w,hw,r,hr,s,hs,k,hk,?_⟩
  change cubicRationalArchMap g*x=cubicRationalArchMap (d*δ)*_
  rw [hx,←mul_assoc,←map_mul,show g*γ=d by unfold g; group,map_mul]
  simp only [_root_.mul_assoc]


/-- A measurable fundamental domain of finite covolume with the two-parameter
truncation of the cubic cusp, for an arbitrary finite adelic twist. -/
theorem cubicBetaArchGroup_reduced_domain (hO : CubicOrrSiegelCoverInput K) (q : CubicFiniteAdeles K) :
    ∃ (D : Finset (GL (Fin 3) K)) (Ω : Set (CubicArchGroup K)) (C : Subgroup (CubicArchGroup K)),
      IsCompact Ω ∧ Ω ⊆ (parabolic K : Set (CubicArchGroup K)) ∧
      IsCompact (C : Set (CubicArchGroup K)) ∧ CompactRows C ∧
      ∃ F, covered D Ω C F ∧ MeasurableSet F ∧
        IsFundamentalDomain (cubicBetaArchGroup q) F (cubicArchHaarMeasure K) ∧
        cubicArchHaarMeasure K F ≠ ⊤ := by
  let : Countable (cubicBetaArchGroup q) := cubicBetaArchGroup_countable q
  let : DiscreteTopology (cubicBetaArchGroup q) := cubicBetaArchGroup_discrete q
  obtain ⟨D₀,Ω,C,t,hc,hΩ,hk,hC,ht,hcov⟩ := cubicBetaArchGroup_siegel_cover hO q
  obtain ⟨Ω',hc',hΩ',hb⟩ := rankTwo_dyadic_cover Ω C t hc hΩ ht
  choose f hf using fun δ : D₀ => ProjGenLinGroup.mk_surjective (δ.val⁻¹).unop
  have he (δ : D₀) : (rationalElement (f δ))⁻¹ = cubicRationalArchMap δ.val := by
    rw [←cubicRationalArchMap_mk,show op (ProjGenLinGroup.mk (f δ)) = δ.val⁻¹ from
      unop_injective (hf δ),map_inv,inv_inv]
  let D := Finset.univ.image f
  let S := ⋃ γ : D, ⋃ i, ⋃ j, translatedBand (rationalElement γ.val)⁻¹ Ω' C i j
  have hm : MeasurableSet S :=
    MeasurableSet.iUnion fun γ => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      (IsCompact.smul (rationalElement γ.val)⁻¹ ((hc'.mul isCompact_singleton).mul hk)).isClosed.measurableSet
  have hS (x : CubicArchGroup K) : ∃ γ : cubicBetaArchGroup q, γ.val*x ∈ S := by
    obtain ⟨γ,δ,w,hw,r,hr,s,hs,k,hk',hx⟩ := hcov x
    obtain ⟨i,j,hu⟩ := hb w hw r s hr hs k hk'
    refine ⟨γ,mem_iUnion.mpr ⟨⟨f δ,Finset.mem_image.mpr ⟨δ,Finset.mem_univ _,rfl⟩⟩,
      mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,?_⟩⟩⟩⟩
    refine Set.mem_smul_set.mpr ⟨_,hu,?_⟩
    change (rationalElement (f δ))⁻¹ * _ = _
    rw [he]
    exact hx.symm
  obtain ⟨F,hF,hfmeas,hfd⟩ := discreteSubgroup_fundamentalDomain_subset
    (cubicArchHaarMeasure K) (cubicBetaArchGroup q) S hm hS
  refine ⟨D,Ω',C,hc',hΩ',hk,hC,F,hF,hfmeas,hfd,?_⟩
  obtain ⟨M,_,hmass⟩ := reducedBody_volume D Ω' C hc' hΩ' hk hC
  have hz : reducedBody D Ω' C (1/2) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro g hg
    obtain ⟨_,hx⟩ := mem_iUnion.mp hg
    obtain ⟨i,_⟩ := mem_iUnion.mp hx
    exact (not_lt_of_ge (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : (1:ℝ) ≤ 2^i.val))
      (lt_of_le_of_lt i.property (by norm_num))
  have hh := hmass F hF (1/2) (by norm_num)
  rw [hz,Set.sdiff_empty] at hh
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh

end SelmerRank

