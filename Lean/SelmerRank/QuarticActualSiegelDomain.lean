import SelmerRank.QuarticArchParabolic
import SelmerRank.RankOneSiegelDomain

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Matrix.ProjGenLinGroup MulOpposite NumberField MeasureTheory
open scoped Classical NumberField nonZeroDivisors MatrixGroups Topology ENNReal Pointwise

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Martin Orr, Height bounds and the Siegel property, Algebra & Number
Theory 12 (2018), 455–478, Sections 2B and 2D, Theorem 2.2, pp. 459–461.
https://msp.org/ant/2018/12-2/ant-v12-n2-p09-s.pdf#page=8

Specialization to Res_{K/ℚ} PGL₂, in the opposite convention via transpose.
The integral group is the stabilizer of the matrix order in the rational
representation g ↦ Ad(g.unop⁻¹), proved in quarticAdjointIntegralGroup_stabilizer
and quarticAdjointMatrixOrder_eq_span.
Take the lower triangular minimal parabolic, positive common diagonal
diag(1,r) and projective orthogonal/unitary compact subgroup. The positive
simple root is r and diag(r⁻¹,1) has the same projective class. The compact
factor Ω in U(ℝ) M(ℝ)⁺ lies in the parabolic and includes the bounded
relative diagonal coordinates. At a complex place a lift of
the compact factor is a scalar multiple of a unitary matrix, so the squared
norm of each column equals the modulus of its determinant, as over ℝ.
Only the finite rational translate covering and these properties are used. -/
def QuarticOrrSiegelCoverInput (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ (D : Finset ((PGL(Fin 2,K))ᵐᵒᵖ)) (Ω : Set (QuarticArchGroup K))
    (C : Subgroup (QuarticArchGroup K)) (t : ℝ),
    IsCompact Ω ∧ Ω ⊆ (quarticArchParabolic K : Set (QuarticArchGroup K)) ∧
    IsCompact (C : Set (QuarticArchGroup K)) ∧ QuarticArchCompactColumns C ∧ 0 < t ∧
    ∀ x : QuarticArchGroup K, ∃ γ ∈ quarticAdjointIntegralGroup K, ∃ δ ∈ D, ∃ w ∈ Ω, ∃ r ≥ t,
      ∃ k ∈ C, x = quarticRationalArchMap γ * (quarticRationalArchMap δ * (w * quarticArchSplit r * k))

theorem quarticBetaArchGroup_siegel_cover (hO : QuarticOrrSiegelCoverInput K) (q : QuarticAdelicClass K) :
    ∃ (D : Finset ((PGL(Fin 2,K))ᵐᵒᵖ)) (Ω : Set (QuarticArchGroup K))
      (C : Subgroup (QuarticArchGroup K)) (t : ℝ),
      IsCompact Ω ∧ Ω ⊆ (quarticArchParabolic K : Set (QuarticArchGroup K)) ∧
      IsCompact (C : Set (QuarticArchGroup K)) ∧ QuarticArchCompactColumns C ∧ 0 < t ∧
      ∀ x : QuarticArchGroup K, ∃ (γ : quarticBetaArchGroup q) (δ : D) (w : QuarticArchGroup K),
        w ∈ Ω ∧ ∃ r ≥ t, ∃ k ∈ C, γ.val * x = quarticRationalArchMap δ.val * (w * quarticArchSplit r * k) := by
  obtain ⟨D,Ω,C,t,hc,hΩ,hC,hcol,ht,hcov⟩ := hO
  obtain ⟨T,hT⟩ := quarticBetaGroup_finite_cosets q
  refine ⟨T * D,Ω,C,t,hc,hΩ,hC,hcol,ht,?_⟩
  intro x
  obtain ⟨γ,hγ,δ,hδ,w,hw,r,hr,k,hk,hx⟩ := hcov x
  obtain ⟨d,hd,hg⟩ := hT γ hγ
  let g := (γ*d⁻¹)⁻¹
  have hm : quarticRationalArchMap g ∈ quarticBetaArchGroup q :=
    ⟨g,(quarticBetaGroup q).inv_mem hg,rfl⟩
  refine ⟨⟨_,hm⟩,⟨d*δ,Finset.mul_mem_mul hd hδ⟩,w,hw,r,hr,k,hk,?_⟩
  change quarticRationalArchMap g*x=quarticRationalArchMap (d*δ)*_
  rw [hx,←mul_assoc,←map_mul,show g*γ=d by unfold g; group,map_mul]
  simp only [_root_.mul_assoc]

def quarticSiegelTranslate {D : Finset ((PGL(Fin 2,K))ᵐᵒᵖ)} (δ : D) : QuarticArchGroup K :=
  quarticRationalArchMap δ.val

def quarticSiegelScale (j : ℕ) : QuarticArchGroup K := quarticArchSplit (2^j)

/-- The actual beta subgroup has finite covolume and a common-dilation
cutoff with a quantitative complement estimate. -/
theorem quarticBetaArchGroup_reduced_domain (hO : QuarticOrrSiegelCoverInput K) (q : QuarticAdelicClass K) :
    ∃ (D : Finset ((PGL(Fin 2,K))ᵐᵒᵖ)) (Ω : Set (QuarticArchGroup K))
      (C : Subgroup (QuarticArchGroup K)),
      IsCompact Ω ∧ Ω ⊆ (quarticArchParabolic K : Set (QuarticArchGroup K)) ∧
      IsCompact (C : Set (QuarticArchGroup K)) ∧
      ∃ F ⊆ siegelBandUnion (quarticSiegelTranslate (D:=D)) Ω quarticSiegelScale C 0,
        MeasurableSet F ∧ IsFundamentalDomain (quarticBetaArchGroup q) F (quarticArchHaarMeasure K) ∧
        quarticArchHaarMeasure K F ≠ ⊤ ∧
        ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ T : ℝ, 1 ≤ T →
          quarticArchHaarMeasure K (F \ siegelBody (quarticSiegelTranslate (D:=D)) Ω quarticSiegelScale C T)
            ≤ M * (ENNReal.ofReal T)⁻¹ := by
  let : Countable (quarticBetaArchGroup q) := quarticBetaArchGroup_countable q
  let : DiscreteTopology (quarticBetaArchGroup q) := quarticBetaArchGroup_discrete q
  obtain ⟨D,Ω,C,t,hc,hΩ,hC,hcol,ht,hcov⟩ := quarticBetaArchGroup_siegel_cover hO q
  let v : InfinitePlace K := Classical.choice inferInstance
  obtain ⟨Ω',hc',hΩ',hf⟩ := rankOneSiegel_reduced_domain (quarticArchHaarMeasure K)
    (quarticBetaArchGroup q) (quarticArchParabolic K) C (quarticSiegelTranslate (D:=D))
    Ω hc hΩ hC quarticArchSplit quarticArchSplit_continuousOn
    (fun t _ => quarticArchSplit_mem t) quarticArchSplit_mul (quarticArchSplit_commute C hcol)
    quarticArchParabolicContract quarticArchParabolicContract_continuousOn quarticArchParabolicContract_eq
    quarticArchUnipotent quarticArchUnipotent_mem quarticArchUnipotent_continuous
    quarticArchUnipotent_sub quarticArchUnipotent_contract
    (fun g => ‖quarticArchAdjointEntry g v 1 1 0 1‖)
    (quarticArchAdjointEntry_continuous v 1 1 0 1).norm (quarticArchUnipotent_size v)
    t ht hcov
  exact ⟨D,Ω',C,hc',hΩ',hC,hf⟩

end SelmerRank
end
