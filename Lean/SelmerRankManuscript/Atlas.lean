import SelmerRankManuscript.ClosedPointApplication
import SelmerRank.HigherCrossingCharts
import SelmerRank.HigherCanonicalLine
import SelmerRank.HigherAtlasLine

/-! Convert a Cartier atlas into line bundles and Weil heights, then apply
the closed-point bound. Source references are to the fixed OpenAI/math tree at
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory
Paths below start at Vojta/Geometry unless prefixed by Transcendence/.
The four `Source*Facts` structures record the external statements and their
specializations. `absolute_of_closed_point` uses them to supply the hypotheses
of the imported `ClosedPointTruncatedBound`.

Logarithmic/Coordinates.lean L24–36 supplies the two crossing definitions.
The field «over» retains the source name, escaped in Lean 4.36. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open AlgebraicGeometry CategoryTheory Filter Topology
open scoped Classical
namespace OAI.NumberTheory.Vojta.Geometry

variable {X S : Scheme.{0}}

/-- A system of étale coordinates identifying the set with the preimage
of the union of selected coordinate hyperplanes. -/
structure CrossingChart (f : X ⟶ S) (D : Set X) {ι : Type}
    (a : X ⟶ 𝔸(ι; S)) (J : Set ι) : Prop where
  finite : _root_.Finite ι
  etale : Etale a
  «over» : a ≫ 𝔸(ι; S) ↘ S = f
  mem_iff : ∀ x, x ∈ D ↔ ∃ i ∈ J, a x ∉ 𝔸(ι; S).basicOpen (AffineSpace.coord S i)

/-- Étale locally, a union of coordinate hyperplanes. -/
def EtaleLocallyCrossing (f : X ⟶ S) (D : Set X) : Prop :=
  ∀ x : X, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧ x ∈ Set.range p ∧
    ∃ (ι : Type) (a : Y ⟶ 𝔸(ι; S)) (J : Set ι), CrossingChart (p ≫ f) (p ⁻¹' D) a J

end OAI.NumberTheory.Vojta.Geometry

namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence
variable {W : Scheme.{0}} {n : ℕ}

theorem atlas_nc {f : W ⟶ rationalBase} {D : Set W}
    (h : HasEtaleCrossingCharts f D n)
    (H : EtaleLocallyCrossing f D → NC f D) : NC f D := by
  apply H
  intro x
  obtain ⟨V,j,hj,hx,a,J,ha,ho,hm⟩ := affine_crossing_charts h x
  exact ⟨V,j,hj,hx,Fin n,a,J,inferInstance,ha,ho,hm⟩

variable [IsIntegral W] {F : Type} [Field F] {I C : Type} (A : CartierAtlas W F I n)

def systemRawFrame (k i : I) (L : A.System C) : W.Rawˣ where
  val x := (systemFrame A k i L x).val
  inv x := ((systemFrame A k i L x)⁻¹).val
  val_inv := funext fun x => Units.mul_inv (systemFrame A k i L x)
  inv_val := funext fun x => Units.inv_mul (systemFrame A k i L x)

def systemRaw (k : I) (L : A.System C) (c : C) : W.Raw :=
  systemSection A k L c

/-- The specialization to the trivial line of LineBundle.regAt_iff_toFn
and coeff_one, SectionOperations.lean. -/
def RegularAtGeneric (W : Scheme.{0}) [IsIntegral W] : Prop :=
  ∀ (x : W) (s : W.Raw),
    (∀ᶠ y in 𝓝 x, algebraMap (W.presheaf.stalk y) W.functionField (s y) =
      @algebraMap _ _ CommRing.toCommSemiring _ (stalkFunctionFieldAlgebra W (genericPoint W))
        (s (genericPoint W))) → W.RegAt x s

def systemLineAtlas (h : RegularAtGeneric W) (k : I) (L : A.System C) :
    LineBundle.Atlas W.𝒪 where
  Frame x u := ∃ i : I, x ∈ Set.range (A.incl i) ∧ u = systemRawFrame A k i L
  eventually := by
    rintro x u ⟨i,hx,rfl⟩
    let : IsOpenImmersion (A.incl i) := A.immersion i
    filter_upwards [(A.incl i).isOpenEmbedding.isOpen_range.mem_nhds hx] with y hy
    exact ⟨i,hy,rfl⟩
  cover x := ⟨_,atlasIndex A x,atlas_index_mem A x,rfl⟩
  compat := by
    rintro x u v ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
    exact (h x (((systemRawFrame A k i L)⁻¹).val * (systemRawFrame A k j L).val)
      (system_frame_transition A k i j L x hi hj)).to𝒪

theorem system_generates (h : RegularAtGeneric W) (k : I) (L : A.System C) :
    (systemLineAtlas A h k L).line.Generates (systemRaw A k L) := by
  constructor
  · intro c x
    let i := atlasIndex A x
    let u := systemRawFrame A k i L
    have hx : x ∈ Set.range (A.incl i) := atlas_index_mem A x
    have hu := (systemLineAtlas A h k L).regAt_line
      (x := x) (u := u) ⟨i,hx,rfl⟩
    apply hu.frame_iff.mpr
    apply Scheme.RegAt.to𝒪
    apply h
    let : IsOpenImmersion (A.incl i) := A.immersion i
    filter_upwards [(A.incl i).isOpenEmbedding.isOpen_range.mem_nhds hx] with y hy
    let e := genericPoint W
    let r (z : W) := algebraMap (W.presheaf.stalk z) W.functionField
    let v (z : W) := systemFrame A k i L z
    let f (z : W) := systemSection A k L c z
    have he (z : W) : r z ((v z)⁻¹).val = (r z (v z).val)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul,Units.inv_mul,map_one])
    have hn (z : W) : r z (v z).val ≠ 0 := ((v z).isUnit.map (r z)).ne_zero
    change r y (((v y)⁻¹).val * f y) = r e (((v e)⁻¹).val * f e)
    have hv : r y (v y).val = atlasCoefficient A k L.generator y * r e (v e).val :=
      system_coefficient A k i L y hy
    have hf : r y (f y) = atlasCoefficient A k L.generator y * r e (f e) :=
      system_section_generic A k L c y
    have nc : atlasCoefficient A k L.generator y ≠ 0 :=
      left_ne_zero_of_mul (hv ▸ hn y)
    rw [map_mul,map_mul,he,he,hv,hf]
    field_simp [hn,nc]
  · intro x
    exact ⟨L.pivot (atlasIndex A x), show IsUnit (systemSection A k L _ x) from
      (system_section_pivot A k L x).symm ▸ isUnit_one⟩

theorem system_point_height [Finite C] (k : I) (L : A.System C)
    {E : Type} [Field E] [NumberField E] (x : W.pt E) :
    absoluteSystemHeight A L x.support =
      Height.logHeight (fun c => x.eval (systemRaw A k L c)) / Module.finrank ℚ E :=
  absolute_system_section_height A k L x.hom

/-- The coefficient of RationalSections.lean, with X.Fn unfolded.
X.atGen is evaluation at the generic point. -/
def sourceCoeff (L : W.Line) (x : W) : W.functionField :=
  let u := (L.exists_frame' x).choose.val
  algebraMap (W.presheaf.stalk x) W.functionField (u x) /
    (@algebraMap _ _ CommRing.toCommSemiring _ (stalkFunctionFieldAlgebra W (genericPoint W)) (u (genericPoint W)))

/-- Direct source statements on the integral scheme W. The trivial line
specialization is written using toFn_genericPoint from SectionOperations. -/
structure SourceLineFacts (W : Scheme.{0}) [IsIntegral W] : Prop where
  -- LineBundle/SectionOperations.lean L175–183, L92–95, L28–30.
  -- Apply regAt_iff_toFn to the trivial line, use coeff_one and
  -- toFn_genericPoint. Its RegAt is Scheme.RegAt by defeq.
  ordinary : RegularAtGeneric W
  -- LineBundle/SectionOperations.lean L175–183, regAt_iff_toFn.
  -- Scheme/FunctionField.lean L40–53 defines Fn, atGen, toFn.
  -- LineBundle/RationalSections.lean L40–46 defines coeff and Regular.
  -- Throughout, the generic stalk map equals id by toFn_genericPoint.
  regular : ∀ (M : W.Line) (x : W) (s : W.Raw),
    M.RegAt x s ↔ ∀ᶠ y in 𝓝 x, algebraMap (W.presheaf.stalk y) W.functionField (s y) =
      sourceCoeff M y * (@algebraMap _ _ CommRing.toCommSemiring _ (stalkFunctionFieldAlgebra W (genericPoint W)) (s (genericPoint W)))
  -- LineBundle/SectionOperations.lean L113, coeff_div.
  div : ∀ (L M : W.Line) (x : W), sourceCoeff (L / M) x = sourceCoeff L x / sourceCoeff M x
  -- LineBundle/SectionOperations.lean L96, coeff_mul.
  mul : ∀ (L M : W.Line) (x : W), sourceCoeff (L * M) x = sourceCoeff L x * sourceCoeff M x
  -- LineBundle/SectionOperations.lean L86, coeff_genericPoint.
  atOne : ∀ (L : W.Line), sourceCoeff L (genericPoint W) = 1

variable (T : SourceLineFacts W)

def atlasSystemLine (k : I) (L : A.System C) : W.Line :=
  (systemLineAtlas A T.ordinary k L).line

def atlasDifferenceLine (k : I) (L : A.Difference) : W.Line :=
  atlasSystemLine A T k L.pos / atlasSystemLine A T k L.neg

theorem system_line_coefficient (k : I) (L : A.System C) (x : W) :
    sourceCoeff (atlasSystemLine A T k L) x = atlasCoefficient A k L.generator x := by
  let u := systemRawFrame A k (atlasIndex A x) L
  have hx := atlas_index_mem A x
  have hu : (atlasSystemLine A T k L).RegAt x u.val :=
    (systemLineAtlas A T.ordinary k L).regAt_line ⟨_,hx,rfl⟩
  have h₁ := ((T.regular _ x _).mp hu).self_of_nhds
  have h₂ := system_coefficient A k _ L x hx
  have hn : (@algebraMap _ _ CommRing.toCommSemiring _ (stalkFunctionFieldAlgebra W (genericPoint W)) (u.val (genericPoint W))) ≠ 0 := by
    have h₀ := ((systemFrame A k (atlasIndex A x) L (genericPoint W)).isUnit.map
      (@algebraMap _ _ CommRing.toCommSemiring _
        (stalkFunctionFieldAlgebra W (genericPoint W)))).ne_zero
    exact h₀
  exact mul_right_cancel₀ hn (h₁.symm.trans h₂)

theorem difference_line_coefficient (k : I) (L : A.Difference) (x : W) :
    sourceCoeff (atlasDifferenceLine A T k L) x = atlasCoefficient A k L.frame x := by
  rw [atlasDifferenceLine,T.div,system_line_coefficient,system_line_coefficient,
    difference_coefficient]

/-- The statements are the existence part of heightSpec, the
specialization of IsWeil.projective to projectiveHeight_eq for finite C,
and the bounded-change, division and isomorphism laws for IsWeil. -/
structure SourceHeightFacts (W : Scheme.{0}) [IsIntegral W] : Prop where
  -- Height/HeightAndCounting.lean L89–100, heightSpec.exists_height.
  -- The integral scheme is proper over Q. Each use supplies that proof.
  exists_height : ∀ (π : W ⟶ rationalBase), IsProper π → ∀ L : W.Line, ∃ f, IsWeil L f
  -- Height/LinearSystems.lean L61–65, IsWeil.projective with
  -- heightSpec.toCenterSpec. Transcendence/Arith/AlgHeight/Basic.lean
  -- L82–86, projectiveHeight_eq (Set.finite_range _) over each E.
  -- The single B precedes E and the point and uses a finite generating family.
  projective : ∀ (π : W ⟶ rationalBase), IsProper π →
    ∀ {J : Type} [Finite J] (L : W.Line) (f : W → ℝ) (s : J → W.Raw),
      IsWeil L f → L.Generates s → ∃ C : ℝ, ∀ {E : Type} [Field E] [NumberField E] (x : W.pt E),
        |f x.support - Height.logHeight (fun j => x.eval (s j)) / Module.finrank ℚ E| ≤ C
  -- Height/Metric.lean L286–290, IsWeil.congr_bound on all field points.
  congr_bound : ∀ (L : W.Line) (f g : W → ℝ), IsWeil L f → ∀ C : ℝ,
    (∀ {E : Type} [Field E] [NumberField E] (x : W.pt E), |g x.support - f x.support| ≤ C) →
    IsWeil L g
  -- Height/Metric.lean L276, IsWeil.div.
  div : ∀ (L M : W.Line) (f g : W → ℝ), IsWeil L f → IsWeil M g →
    IsWeil (L/M) (fun x => f x - g x)
  -- Height/Metric.lean L266, IsWeil.iso in the forward direction.
  iso : ∀ (L M : W.Line) (f : W → ℝ), IsWeil L f → L.Isomorphic M → IsWeil M f

variable (U : SourceHeightFacts W) (π : W ⟶ rationalBase) [IsProper π]

include U π in
theorem system_line_weil [Finite C] (k : I) (L : A.System C) :
    IsWeil (atlasSystemLine A T k L) (absoluteSystemHeight A L) := by
  obtain ⟨f,hf⟩ := U.exists_height π inferInstance (atlasSystemLine A T k L)
  obtain ⟨B,hB⟩ := U.projective π inferInstance _ f _ hf (system_generates A T.ordinary k L)
  apply U.congr_bound _ _ _ hf B
  intro E _ _ x
  rw [abs_sub_comm, system_point_height A k L x]
  exact hB x

def sourceGeneric (W : Scheme.{0}) [IsIntegral W] (s : W.Raw) : W.functionField :=
  @algebraMap _ _ CommRing.toCommSemiring _ (stalkFunctionFieldAlgebra W (genericPoint W))
    (s (genericPoint W))

def sourceRegular (M : W.Line) (f : W.functionField) : Prop :=
  ∀ x : W, ∃ z : W.presheaf.stalk x, algebraMap _ W.functionField z = sourceCoeff M x * f

/-- The source ratio subfield is kept as data to avoid duplicating the
proofs of its subfield axioms. Its carrier below is exactly ratioField. -/
structure SourceBigFacts (W : Scheme.{0}) [IsIntegral W] where
  -- LineBundle/RationalFunctions.lean L83–86, ratioField.
  ratio : W.Line → Subfield W.functionField
  -- The carrier in L83–86 by definition, with toFn_genericPoint.
  mem : ∀ L f, f ∈ ratio L ↔
    ∃ (n : ℕ) (s t : W.Raw), (L^n).Reg s ∧ (L^n).Reg t ∧
      sourceGeneric W s ≠ 0 ∧ sourceGeneric W t = f * sourceGeneric W s
  -- LineBundle/SectionOperations.lean L222, regular_everywhere_iff.
  -- Unfold Regular and fnLocal from LineBundle/RationalSections.lean L25–46.
  regular_everywhere : ∀ (L : W.Line) (f : W.functionField),
    sourceRegular L f ↔ ∃ s, L.Reg s ∧ sourceGeneric W s = f
  -- LineBundle/RationalFunctions.lean L33, eff_iff_atGen.
  eff_iff_atGen : ∀ L : W.Line, Eff L ↔ ∃ s, L.Reg s ∧ sourceGeneric W s ≠ 0
  -- LineBundle/RationalFunctions.lean L145–148, big_of_isAlgebraic.
  -- The final application obtains compactness and quasi-separatedness from properness.
  big_of_isAlgebraic : ∀ [CompactSpace W] [QuasiSeparatedSpace W] (L : W.Line), QEff L →
    Algebra.IsAlgebraic (ratio L) W.functionField → Big L

theorem difference_line_big [Algebra ℚ F] [CompactSpace W] [QuasiSeparatedSpace W]
    (V : SourceBigFacts W) (k : I) (L : A.Difference) (hb : A.BigBySections L.frame) :
    Big (atlasDifferenceLine A T k L) := by
  let M := atlasDifferenceLine A T k L
  have hr (a : W.functionField)
      (ha : ∀ x : W, ∃ z : W.presheaf.stalk x, algebraMap _ W.functionField z =
        atlasCoefficient A k L.frame x * a) :
      ∃ s, M.Reg s ∧ sourceGeneric W s = a := by
    apply (V.regular_everywhere M a).mp
    intro x
    rw [show sourceCoeff M x = _ from difference_line_coefficient A T k L x]
    exact ha x
  apply V.big_of_isAlgebraic
  · obtain ⟨s,_,hs,hsr,_⟩ := hb
    have hne : ∀ i, L.frame i ≠ 0 := fun i => div_ne_zero (L.pos.ne i) (L.neg.ne i)
    obtain ⟨t,ht,he⟩ := hr _ (atlas_coefficient_regular A k L.frame hne s hsr)
    refine ⟨1,by decide,?_⟩
    rw [pow_one,V.eff_iff_atGen]
    refine ⟨t,ht,?_⟩
    rw [he]
    exact div_ne_zero ((map_ne_zero_iff _ (atlasFunctionField A k).symm.injective).mpr hs)
      ((map_ne_zero_iff _ (atlasFunctionField A k).symm.injective).mpr (hne _))
  · have htop : V.ratio M = ⊤ := by
      apply atlas_section_ratios A k L.frame (fun i => div_ne_zero (L.pos.ne i) (L.neg.ne i)) hb
      intro a b hn ha hb'
      obtain ⟨t,ht,et⟩ := hr a ha
      obtain ⟨s,hs,es⟩ := hr b hb'
      apply (V.mem M _).mpr
      exact ⟨1,s,t,by simpa using hs,by simpa using ht,es ▸ hn,by rw [et,es,div_mul_cancel₀ _ hn]⟩
    change Algebra.IsAlgebraic (V.ratio M) W.functionField
    rw [htop]
    exact ⟨fun x => isAlgebraic_algebraMap (⟨x,trivial⟩ : (⊤ : Subfield W.functionField))⟩

open Module KaehlerDifferential

omit [IsProper π] in
/-- Project-specific use of canonical_line_coeff. The remaining data
are the generic determinant normalization and its actual chart values. -/
theorem difference_line_canonical [Algebra ℚ F] [Algebra ℚ W.functionField]
    (k : I) (L : A.Difference) (B : W.IdealSheafData) (h : A.IsLogCanonical L.frame B)
    (b : Basis (Fin n) W.functionField Ω[W.functionField⁄ℚ])
    (cη sη : W.functionField) (hc : cη ≠ 0) (hs : sη ≠ 0)
    (hd : ∀ i y, canonicalLocalData A B b (sourceCoeff (canonical π))
      (sourceCoeff (boundaryLine (Set.range B.subschemeι))) cη sη i y) :
    (atlasDifferenceLine A T k L).Isomorphic (logCanonical π (Set.range B.subschemeι)) := by
  let N := logCanonical π (Set.range B.subschemeι)
  let M := atlasDifferenceLine A T k L
  obtain ⟨t,_,ht⟩ := canonical_line_coeff A L.frame B b _ _ cη sη k
    (fun i => div_ne_zero (L.pos.ne i) (L.neg.ne i)) hc hs h hd
  choose u hu using ht
  let v : W.Rawˣ := {
    val := fun x => (u x).val
    inv := fun x => ((u x)⁻¹).val
    val_inv := funext fun x => Units.mul_inv (u x)
    inv_val := funext fun x => Units.inv_mul (u x) }
  have hv (x : W) : algebraMap (W.presheaf.stalk x) W.functionField (v.val x) =
      sourceCoeff (N/M) x * t := by
    rw [T.div,show sourceCoeff M x = _ from difference_line_coefficient A T k L x]
    unfold N logCanonical
    rw [T.mul]
    exact (hu x).symm
  have hg : sourceGeneric W v.val = t := by
    have e := hv (genericPoint W)
    rw [T.atOne,one_mul] at e
    exact e
  have hr : (N/M).Reg v.val := by
    intro x
    apply (T.regular _ x v.val).mpr
    exact Eventually.of_forall fun y => (hv y).trans (congrArg (sourceCoeff (N/M) y * ·) hg.symm)
  exact ⟨v, (div_eq_iff_eq_mul.mp hr.eq_principalLine).symm⟩

/-- Hom.spOs and Hom.spFn of Scheme/FunctionField.lean, with Os and Fn
unfolded to the ordinary Mathlib stalk and function field. -/
def sourceStalkMap (f : W ⟶ rationalBase) (x : W) : ℚ →+* W.presheaf.stalk x :=
  (Pi.evalRingHom W.Os x).comp (Scheme.Hom.spCoord (R := ℚ) f)

def sourceFieldMap (f : W ⟶ rationalBase) : ℚ →+* W.functionField :=
  sourceStalkMap f (genericPoint W)

/-- Data and laws of the ordinary smooth volume.
The variable Vol is SmoothN.volume from Volume.lean. -/
structure SourceSmoothFacts (W : Scheme.{0}) [IsIntegral W] : Prop where
  -- Logarithmic/AffineChart.lean L154–157, EtaleLocallyCrossing.nc.
  -- L44–57 records labels, supports, snc for the selected hyperplanes.
  crossing : ∀ (π : W ⟶ rationalBase) (D : Set W), EtaleLocallyCrossing π D → NC π D
  -- Logarithmic/Reduced.lean L234–240, NC.isCartier over reduced Spec Q.
  cartier : ∀ (π : W ⟶ rationalBase) (D : Set W), NC π D → (boundaryIdeal D).IsCartier
  -- Logarithmic/Boundary.lean L27–29, L47, L123, cuts_boundary.reg,
  -- cuts_boundary.stalk and Cuts.regular at the generic point followed by
  -- nonZeroDivisors.ne_zero. The latter is used in LocalFormula.chartGeneratorThm.
  boundary : ∀ (D : Set W), (boundaryIdeal D).IsCartier →
    (boundaryLine D).Reg (boundarySection D) ∧
    (∀ x : W, (boundaryIdeal D).stalk x = Ideal.span {boundarySection D x}) ∧
      boundarySection D (genericPoint W) ≠ 0
  -- Transcendence/Geo/Smooth/Criterion.lean L218,
  -- smoothOfRelativeDimension_iff_rdim gives SmoothN over Spec Q.
  -- Take Vol := SmoothN.volume in Logarithmic/Volume.lean L18–41.
  -- In order the conjuncts are SmoothN.exists_chart and volume_chart,
  -- Logarithmic/JacobianScalar.lean L86 regAt_volume on regAt_dx (exact use
  -- in Logarithmic/LocalFormula.lean L54–57), and SmoothN.genericVolume_det
  -- in Logarithmic/LocalFormula.lean L76–81 with IsUnit.ne_zero.
  smooth_volume : ∀ (π : W ⟶ rationalBase) (m : ℕ), SmoothOfRelativeDimension m π →
    ∃ Vol : ∀ x : W, (Fin m → W.Os x) → W.Os x,
      (∀ x, ∃ z : Fin m → W.Os x, π.Chart x z) ∧
      (∀ x z, π.Chart x z → IsUnit (Vol x z)) ∧
      (∀ x (w : Fin m → W.Raw), (∀ i, W.RegAt x (w i)) →
        (canonical π).RegAt x (fun y => Vol y (fun i => w i y))) ∧
      (letI : Algebra ℚ W.functionField := (sourceFieldMap π).toAlgebra
        ∃ (b : Basis (Fin m) W.functionField Ω[W.functionField⁄ℚ]) (c : W.functionField),
          c ≠ 0 ∧ ∀ z : Fin m → W.functionField,
            (show W.functionField from Vol (genericPoint W) z) =
              c * b.det (fun j => D ℚ W.functionField (z j)))
  -- Logarithmic/LocalFormula.lean L33–42, (Sp.chart_iff.mp hz).2,
  -- pt_ptOs_sp and Sp.toRingHom_pt, then Transcendence/Geo/Smooth/
  -- RingCriterion.lean L146–152, FormalChart.basis and basis_apply.
  -- The base structure is spOs. canonical_atlas_data transports it explicitly.
  basis : ∀ (π : W ⟶ rationalBase) (x : W) (m : ℕ) (z : Fin m → W.Os x), π.Chart x z →
    letI : Algebra ℚ (W.presheaf.stalk x) := (sourceStalkMap π x).toAlgebra
    ∃ d : Basis (Fin m) (W.presheaf.stalk x)
      Ω[(W.presheaf.stalk x)⁄ℚ], ∀ i, d i = D ℚ (W.presheaf.stalk x) (z i)
  -- Scheme/FunctionField.lean L85–88, Scheme.RegAt.toFn.
  toFn : ∀ x (s : W.Raw), W.RegAt x s →
    algebraMap (W.presheaf.stalk x) W.functionField (s x) = sourceGeneric W s
  -- LineBundle/SectionOperations.lean L28, Scheme.toFn_genericPoint.
  generic : ∀ s : W.Raw, sourceGeneric W s = (show W.functionField from s (genericPoint W))

variable (V : SourceSmoothFacts W)

include T V in
omit [IsProper π] in
theorem canonical_atlas_data [Algebra ℚ F]
    (B : W.IdealSheafData) (hs : SmoothOfRelativeDimension n π)
    (hn : NC π (Set.range B.subschemeι)) [IsReduced B.subscheme] :
    letI : Algebra ℚ W.functionField := (sourceFieldMap π).toAlgebra
    ∃ (b : Basis (Fin n) W.functionField Ω[W.functionField⁄ℚ]) (cη sη : W.functionField),
      cη ≠ 0 ∧ sη ≠ 0 ∧ ∀ i y, canonicalLocalData A B b (sourceCoeff (canonical π))
        (sourceCoeff (boundaryLine (Set.range B.subschemeι))) cη sη i y := by
  let : Algebra ℚ W.functionField := (sourceFieldMap π).toAlgebra
  let D₀ := Set.range B.subschemeι
  have hb : boundaryIdeal D₀ = B := by
    refine Eq.trans ?_ (reduced_boundary B)
    apply congrArg Scheme.IdealSheafData.vanishingIdeal
    apply TopologicalSpace.Closeds.ext
    change closure D₀ = (B.support : Set W)
    rw [show D₀ = (B.support : Set W) from B.range_subschemeι,B.support.isClosed.closure_eq]
  obtain ⟨hr,he,hsη⟩ := V.boundary D₀ (V.cartier π D₀ hn)
  obtain ⟨vol,hchart,hunit,hreg,hdet⟩ := V.smooth_volume π n hs
  obtain ⟨b,cη,hcη,hd⟩ := hdet
  let s := boundarySection D₀
  refine ⟨b,cη,sourceGeneric W s,hcη,?_,?_⟩
  · rw [V.generic]
    exact hsη
  intro i y
  let x := A.incl i y
  let S := W.presheaf.stalk x
  let := ((atlasStalkHom A i y).comp (algebraMap ℚ (A.RingAt i))).toAlgebra
  obtain ⟨z,hz⟩ := hchart x
  have hd₀ := V.basis π x n z hz
  have halg : (sourceStalkMap π x).toAlgebra = ((atlasStalkHom A i y).comp
      (algebraMap ℚ (A.RingAt i))).toAlgebra := Subsingleton.elim _ _
  rw [halg] at hd₀
  obtain ⟨d,hd'⟩ := hd₀
  have hv := hunit x z hz
  choose w hw ew using fun j => W.exists_regAt (z j)
  let t : W.Raw := fun y => vol y (fun j => w j y)
  have ht : (canonical π).RegAt x t := hreg x w hw
  have htv : t x = vol x z := congrArg (vol x) (funext ew)
  have hvol : sourceGeneric W t = cη * b.det (fun j =>
      D ℚ W.functionField (algebraMap S W.functionField (z j))) := by
    rw [V.generic]
    have hz' (j : Fin n) : algebraMap S W.functionField (z j) =
        (show W.functionField from w j (genericPoint W)) := by
      rw [← ew j]
      exact (V.toFn x (w j) (hw j)).trans (V.generic _)
    simp_rw [hz']
    exact hd (fun j => w j (genericPoint W))
  have ht' := ((T.regular _ x _).mp ht).self_of_nhds
  have hr' := ((T.regular _ x _).mp (hr x)).self_of_nhds
  refine ⟨s x,z,d,hv.unit,?_,hd',?_,hr'⟩
  · have eh := he x
    rw [hb] at eh
    exact eh
  · change algebraMap S W.functionField (vol x z) = _
    rw [← htv, ← hvol]
    exact ht'

/-- The precise external statements for a fixed scheme, with no
reference to the conductor atlas, divisor, points or height inequality. -/
structure SourceFacts (W : Scheme.{0}) [IsIntegral W] where
  lines : SourceLineFacts W
  heights : SourceHeightFacts W
  big : SourceBigFacts W
  smooth : SourceSmoothFacts W

/-- Supply the two Weil heights, bigness and the normal crossings condition
for the closed-point bound over ℚ with degree bound `[K : ℚ]`. -/
theorem absolute_of_closed_point {K : Type} [Field K] [NumberField K]
    (H : ClosedPointTruncatedBound)
    (facts : ∀ (X : Scheme.{0}) [IsIntegral X], SourceFacts X) :
    AbsolutePointHeightBound K := by
  intro X f B m p M F _ _ I _ A L N hL hN ε hε
  let : IsIntegral X := p.integral
  let : IsProper f := p.proper
  let : IsReduced B.subscheme := p.reduced
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  let k := atlasIndex A (genericPoint X)
  let : Algebra ℚ X.functionField := (sourceFieldMap f).toAlgebra
  let S := facts X
  let T := S.lines
  let U := S.heights
  have nc := atlas_nc p.crossings (S.smooth.crossing f _)
  have hb := difference_line_big A T S.big k N hN
  have hh (D : A.Difference) : IsWeil (atlasDifferenceLine A T k D) (atlasHeight A D) :=
    U.div _ _ _ _ (system_line_weil A T U f k D.pos) (system_line_weil A T U f k D.neg)
  obtain ⟨b,cη,sη,hc,hs,hd⟩ := canonical_atlas_data A T f S.smooth B p.smooth nc
  have hi := difference_line_canonical A T f k L B hL b cη sη hc hs hd
  exact closed_point_application A M L N H p nc _ hb (U.iso _ _ _ (hh L) hi) (hh N) ε hε

end SelmerRank.HigherRecord
