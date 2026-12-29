import SelmerRank.CubicArchIntegralOrbits
import SelmerRank.ExactOrbitUnfolding

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal Pointwise MatrixGroups

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

open CubicSiegel

def cubicArchWindowWeight (r f : ArchSpace K) (g : CubicArchGroup K)
    (W : Set (CubicArchGroup K)) : ℝ≥0∞ :=
  (Nat.card (stabilizer (CubicArchGroup K) r):ℝ≥0∞)⁻¹*windowMultiplicity r f g W

omit [NumberField K] in
theorem cubicArchWindowWeight_measurable (r : ArchSpace K)
    [Finite (stabilizer (CubicArchGroup K) r)] (u : CubicArchGroup K)
    (W : Set (CubicArchGroup K)) (hW : MeasurableSet W) :
    Measurable (fun g=>cubicArchWindowWeight r (u • r) g W) := by
  let : Fintype (stabilizer (CubicArchGroup K) r) := Fintype.ofFinite _
  unfold cubicArchWindowWeight
  simp_rw [windowMultiplicity_eq]
  apply Measurable.const_mul
  exact Measurable.tsum fun s=>
    (measurable_const.indicator hW).comp ((measurable_inv.mul_const u).mul_const s.val)

theorem cubicBetaArchOrbitUnfolding (q : CubicAdelicClass K)
    (f : TernaryCubic K) (r : ArchSpace K)
    [Finite (stabilizer (CubicArchGroup K) r)] (u : CubicArchGroup K)
    (hu : u • r=archEmbed f)
    (F W : Set (CubicArchGroup K))
    (hF : IsFundamentalDomain (cubicBetaArchGroup (cubicAdelicNormalizedBeta q)) F (cubicArchHaarMeasure K))
    (hW : MeasurableSet W) (hw : W⁻¹=W) :
    (∫⁻ g in F,∑' x : MulAction.orbit (cubicBetaGroup (cubicAdelicNormalizedBeta q)) f,
        cubicArchWindowWeight r (archEmbed x.val) g W ∂cubicArchHaarMeasure K)=
      cubicArchHaarMeasure K W/(Nat.card (stabilizer (cubicBetaGroup (cubicAdelicNormalizedBeta q)) f):ℝ≥0∞) := by
  let G := CubicArchGroup K
  let Γ := cubicBetaArchGroup (cubicAdelicNormalizedBeta q)
  let μ := cubicArchHaarMeasure K
  let : Countable Γ := cubicBetaArchGroup_countable (cubicAdelicNormalizedBeta q)
  let : Finite (stabilizer G (archEmbed f)) :=
    hu ▸ Finite.of_equiv _ (stabilizerEquivStabilizerOfOrbitRel (show orbitRel G (ArchSpace K) r (u • r) from ⟨u⁻¹,inv_smul_smul u r⟩)).toEquiv
  let : Finite (stabilizer Γ (u • r)) := by
    rw [hu]
    exact Finite.of_injective (fun a : stabilizer Γ (archEmbed f)=>
      (⟨a.val.val,a.property⟩ : stabilizer G (archEmbed f)))
      (fun _ _ he=>Subtype.ext (Subtype.ext (congrArg (fun a : stabilizer G (archEmbed f)=>a.val) he)))
  have h := normalizedOrbitMultiplicity_integral Γ μ hF r u W hW
  have hterm (g : G) :
      (∑' x : MulAction.orbit (cubicBetaGroup (cubicAdelicNormalizedBeta q)) f,
        cubicArchWindowWeight r (archEmbed x.val) g W)=
        normalizedOrbitMultiplicity Γ r u W g := by
    unfold cubicArchWindowWeight normalizedOrbitMultiplicity
    rw [ENNReal.tsum_mul_left,hu]
    congr 1
    exact (cubicBetaArchOrbitEquiv q f).tsum_eq (fun x=>
      windowMultiplicity r x.val g W)
  simp_rw [hterm]
  rw [h,hw,hu,←Nat.card_congr (cubicBetaArchStabilizerEquiv q f)]

abbrev CubicBetaIntegralPoint (q : CubicAdelicClass K) (f : TernaryCubic K) :=
  IntegralOrbitPoint (G := (PGL(Fin 3,K))ᵐᵒᵖ) f
    (fun h=>cubicAdelicIntegral (cubicAdelicNormalizedBeta q • cubicAdelicModel h))

abbrev CubicBetaIntegralOrbit (q : CubicAdelicClass K) (f : TernaryCubic K) :=
  IntegralOrbitQuotient (cubicBetaGroup (cubicAdelicNormalizedBeta q)) f
    (fun h=>cubicAdelicIntegral (cubicAdelicNormalizedBeta q • cubicAdelicModel h))

theorem cubic_countable : Countable (TernaryCubic K) := by
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  exact Function.Injective.countable (f:=TernaryCubic.coordinates) fun x y h=>by
    rw [←TernaryCubic.ofCoordinates_coordinates x,←TernaryCubic.ofCoordinates_coordinates y,h]

theorem cubicBetaIntegralOrbit_exists_arch (q : CubicAdelicClass K) (f : TernaryCubic K)
    (r : ArchSpace K) (u : CubicArchGroup K)
    (hu : u • r=archEmbed f) (o : CubicBetaIntegralOrbit q f) :
    ∃ g : CubicArchGroup K,g • r=archEmbed o.out.val := by
  let t := integralOrbitRepresentative (cubicBetaGroup (cubicAdelicNormalizedBeta q)) f
    (fun h=>cubicAdelicIntegral (cubicAdelicNormalizedBeta q • cubicAdelicModel h)) o
  refine ⟨cubicRationalArchMap t*u,?_⟩
  rw [mul_smul,hu,←cubicRationalArchMap_smul,integralOrbitRepresentative_spec]

theorem cubicBetaIntegralOrbit_window_measurable (q : CubicAdelicClass K) (f : TernaryCubic K)
    (r : ArchSpace K) [Finite (stabilizer (CubicArchGroup K) r)] (u : CubicArchGroup K)
    (hu : u • r=archEmbed f) (W : Set (CubicArchGroup K)) (hW : MeasurableSet W)
    (o : CubicBetaIntegralOrbit q f) :
    Measurable (fun g=>∑' x : MulAction.orbit (cubicBetaGroup (cubicAdelicNormalizedBeta q)) o.out.val,
      cubicArchWindowWeight r (archEmbed x.val) g W) := by
  let : Countable (TernaryCubic K) := cubic_countable
  obtain ⟨b,hb⟩ := cubicBetaIntegralOrbit_exists_arch q f r u hu o
  apply Measurable.tsum
  rintro ⟨x,γ,hγ⟩
  have he : archEmbed x=(cubicRationalArchMap γ.val*b) • r := by
    change γ.val • o.out.val=x at hγ
    rw [←hγ,cubicRationalArchMap_smul,mul_smul,hb]
  rw [he]
  exact cubicArchWindowWeight_measurable r _ W hW

/-- The whole integral lattice of one rational orbit in a normalized
finite-adelic class unfolds to the sum of its arithmetic stabilizer
reciprocals, with the same archimedean window. -/
theorem cubicBetaLatticeUnfolding (q : CubicAdelicClass K)
    (f : TernaryCubic K) (r : ArchSpace K)
    [Finite (stabilizer (CubicArchGroup K) r)] (u : CubicArchGroup K)
    (hu : u • r=archEmbed f)
    (F W : Set (CubicArchGroup K))
    (hF : IsFundamentalDomain (cubicBetaArchGroup (cubicAdelicNormalizedBeta q)) F (cubicArchHaarMeasure K))
    (hW : MeasurableSet W) (hw : W⁻¹=W) :
    (∫⁻ g in F,∑' x : CubicBetaIntegralPoint q f,
        cubicArchWindowWeight r (archEmbed x.val) g W ∂cubicArchHaarMeasure K)=
      cubicArchHaarMeasure K W*
        ∑' o : CubicBetaIntegralOrbit q f,(Nat.card (stabilizer (cubicBetaGroup (cubicAdelicNormalizedBeta q)) o.out.val):ℝ≥0∞)⁻¹ := by
  let : Countable (TernaryCubic K) := cubic_countable
  let P := CubicBetaIntegralPoint q f
  let Q := CubicBetaIntegralOrbit q f
  let e := cubicIntegralOrbitPointEquiv q f
  have he (o : Q) (x : MulAction.orbit (cubicBetaGroup (cubicAdelicNormalizedBeta q)) o.out.val) : (e ⟨o,x⟩).val=x.val := rfl
  have hsum (g : CubicArchGroup K) :
      (∑' x : P,cubicArchWindowWeight r (archEmbed x.val) g W)=
        ∑' o : Q,∑' x : MulAction.orbit (cubicBetaGroup (cubicAdelicNormalizedBeta q)) o.out.val,
          cubicArchWindowWeight r (archEmbed x.val) g W := by
    rw [←e.tsum_eq,ENNReal.tsum_sigma']
    simp only [he]
    rfl
  change (∫⁻ g in F,∑' x : P,cubicArchWindowWeight r (archEmbed x.val) g W ∂cubicArchHaarMeasure K)=_
  simp_rw [hsum]
  rw [lintegral_tsum (fun o : Q=>(cubicBetaIntegralOrbit_window_measurable q f r u hu W hW o).aemeasurable)]
  have hterm (o : Q) :
      (∫⁻ g in F,∑' x : MulAction.orbit (cubicBetaGroup (cubicAdelicNormalizedBeta q)) o.out.val,
          cubicArchWindowWeight r (archEmbed x.val) g W ∂cubicArchHaarMeasure K)=
        cubicArchHaarMeasure K W/(Nat.card (stabilizer (cubicBetaGroup (cubicAdelicNormalizedBeta q)) o.out.val):ℝ≥0∞) := by
    obtain ⟨g,hg⟩ := cubicBetaIntegralOrbit_exists_arch q f r u hu o
    exact cubicBetaArchOrbitUnfolding q o.out.val r g hg F W hF hW hw
  simp_rw [hterm,div_eq_mul_inv,ENNReal.tsum_mul_left]
  rfl

end SelmerRank
