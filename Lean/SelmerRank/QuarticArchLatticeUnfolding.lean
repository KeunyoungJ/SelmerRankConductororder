import SelmerRank.QuarticArchOrbitUnfolding

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section
open NumberField MeasureTheory MulAction Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical NumberField MatrixGroups ENNReal Pointwise

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev QuarticBetaIntegralPoint (q : QuarticAdelicClass K) (f : BinaryQuartic K) :=
  IntegralOrbitPoint (G:=(PGL(Fin 2,K))ᵐᵒᵖ) f
    (fun h=>quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel h))

abbrev QuarticBetaIntegralOrbit (q : QuarticAdelicClass K) (f : BinaryQuartic K) :=
  IntegralOrbitQuotient (quarticBetaGroup q) f
    (fun h=>quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel h))

theorem quarticRationalOrbit_nonsingular (f : BinaryQuartic K) (hf : f.nonsingular)
    (h : BinaryQuartic K) (hh : h∈MulAction.orbit ((PGL(Fin 2,K))ᵐᵒᵖ) f) : h.nonsingular := by
  obtain ⟨g,hg⟩ := hh
  obtain ⟨a,ha⟩ := ProjGenLinGroup.mk_surjective g.unop
  have he : op (ProjGenLinGroup.mk a)=g := unop_injective ha
  change g • f=h at hg
  rw [←he,quarticProjective_smul_mk] at hg
  rw [←hg]
  exact (f.normalized_transform a.val a.det_ne_zero).2.2.mpr hf

theorem quartic_countable : Countable (BinaryQuartic K) := by
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  exact Function.Injective.countable (f:=BinaryQuartic.coeffs) fun x y h=>by
    rw [←BinaryQuartic.ofCoeffs_coeffs x,←BinaryQuartic.ofCoeffs_coeffs y,h]

theorem quarticBetaIntegralOrbit_exists_arch (q : QuarticAdelicClass K) (f : BinaryQuartic K)
    (r : QuarticArchSpace K) (u : QuarticArchGroup K)
    (hu : u • r=quarticArchEmbedding f) (o : QuarticBetaIntegralOrbit q f) :
    ∃ g : QuarticArchGroup K,g • r=quarticArchEmbedding o.out.val := by
  let t := integralOrbitRepresentative (quarticBetaGroup q) f
    (fun h=>quarticAdelicIntegral (quarticAdelicNormalizedBeta q • quarticAdelicModel h)) o
  refine ⟨quarticRationalArchMap t*u,?_⟩
  rw [mul_smul,hu,←quarticRationalArchMap_smul,integralOrbitRepresentative_spec]

theorem quarticBetaIntegralOrbit_window_measurable (q : QuarticAdelicClass K) (f : BinaryQuartic K)
    (r : QuarticArchSpace K) (hr : ∀ v,(r v).nonsingular) (u : QuarticArchGroup K)
    (hu : u • r=quarticArchEmbedding f) (W : Set (QuarticArchGroup K)) (hW : MeasurableSet W)
    (o : QuarticBetaIntegralOrbit q f) :
    Measurable (fun g=>∑' x : MulAction.orbit (quarticBetaGroup q) o.out.val,
      quarticArchWindowWeight r (quarticArchEmbedding x.val) g W) := by
  let : Countable (BinaryQuartic K) := quartic_countable
  obtain ⟨b,hb⟩ := quarticBetaIntegralOrbit_exists_arch q f r u hu o
  apply Measurable.tsum
  rintro ⟨x,γ,hγ⟩
  have he : quarticArchEmbedding x=(quarticRationalArchMap γ.val*b) • r := by
    change γ.val • o.out.val=x at hγ
    rw [←hγ,quarticRationalArchMap_smul,mul_smul,hb]
  rw [he]
  exact quarticArchWindowWeight_measurable r hr _ W hW

/-- The whole integral lattice of one rational orbit in a normalized
finite-adelic class unfolds to the sum of its arithmetic stabilizer
reciprocals, with the same archimedean window. -/
theorem quarticBetaLatticeUnfolding (q : QuarticAdelicClass K)
    (f : BinaryQuartic K) (hf : f.nonsingular) (r : QuarticArchSpace K)
    (hr : ∀ v,(r v).nonsingular) (u : QuarticArchGroup K)
    (hu : u • r=quarticArchEmbedding f)
    (F W : Set (QuarticArchGroup K))
    (hF : IsFundamentalDomain (quarticBetaArchGroup q) F (quarticArchHaarMeasure K))
    (hW : MeasurableSet W) (hw : W⁻¹=W) :
    (∫⁻ g in F,∑' x : QuarticBetaIntegralPoint q f,
        quarticArchWindowWeight r (quarticArchEmbedding x.val) g W ∂quarticArchHaarMeasure K)=
      quarticArchHaarMeasure K W*
        ∑' o : QuarticBetaIntegralOrbit q f,(Nat.card (stabilizer (quarticBetaGroup q) o.out.val):ℝ≥0∞)⁻¹ := by
  let : Countable (BinaryQuartic K) := quartic_countable
  let P := QuarticBetaIntegralPoint q f
  let Q := QuarticBetaIntegralOrbit q f
  let e := quarticIntegralOrbitPointEquiv q f
  have he (o : Q) (x : MulAction.orbit (quarticBetaGroup q) o.out.val) : (e ⟨o,x⟩).val=x.val := rfl
  have hsum (g : QuarticArchGroup K) :
      (∑' x : P,quarticArchWindowWeight r (quarticArchEmbedding x.val) g W)=
        ∑' o : Q,∑' x : MulAction.orbit (quarticBetaGroup q) o.out.val,
          quarticArchWindowWeight r (quarticArchEmbedding x.val) g W := by
    rw [←e.tsum_eq,ENNReal.tsum_sigma']
    simp only [he]
    rfl
  change (∫⁻ g in F,∑' x : P,quarticArchWindowWeight r (quarticArchEmbedding x.val) g W ∂quarticArchHaarMeasure K)=_
  simp_rw [hsum]
  rw [lintegral_tsum (fun o : Q=>(quarticBetaIntegralOrbit_window_measurable q f r hr u hu W hW o).aemeasurable)]
  have hterm (o : Q) :
      (∫⁻ g in F,∑' x : MulAction.orbit (quarticBetaGroup q) o.out.val,
          quarticArchWindowWeight r (quarticArchEmbedding x.val) g W ∂quarticArchHaarMeasure K)=
        quarticArchHaarMeasure K W/(Nat.card (stabilizer (quarticBetaGroup q) o.out.val):ℝ≥0∞) := by
    obtain ⟨g,hg⟩ := quarticBetaIntegralOrbit_exists_arch q f r u hu o
    exact quarticBetaArchOrbitUnfolding q o.out.val (quarticRationalOrbit_nonsingular f hf _ o.out.property.1)
      r hr g hg F W hF hW hw
  simp_rw [hterm,div_eq_mul_inv,ENNReal.tsum_mul_left]
  rfl

end SelmerRank
