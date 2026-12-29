import SelmerRank.GraphPlaceHeight
import Conductor.GraphVojta

set_option autoImplicit false
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory MvPolynomial
open scoped NumberField Classical

namespace SelmerRank

open Conductor.Diagonal Conductor.Diagonal.Graph Conductor.Diagonal.Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type} [Field K] [NumberField K]
variable {n : ℕ} [NeZero n]

abbrev fieldBase (K : Type) [CommRing K] := Spec (CommRingCat.of K)

omit [NumberField K] in
theorem graphAffine_ne_zero (x : Fin n → K) (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (hne : ∃ i j, x i ≠ x j) : affine x ≠ 0 := by
  obtain ⟨i,j,hij⟩ := hne
  let b : Choice n := fun _ => false
  intro he
  have hh := congrFun he (b,(0,b),(0,b),(0,b),((i,j),b))
  simp [affine,segre,directions,Directions.tensor,lines,minors,sections,b,(hx 0).1,
    sub_ne_zero.mpr (hx 0).2,sub_ne_zero.mpr hij] at hh

omit [NeZero n] in
theorem graphAffine_eval (x : Fin n → K) (k : Index n) :
    aeval x (parametrization n k) = affine x k := by
  simp only [parametrization,affine,segre,directions,Directions.tensor,lines,minors,sections,map_prod,
    map_mul,map_sub,apply_ite (aeval x),aeval_X,map_one]

/-- The underlying homogeneous prime of a projective point defined over K,
viewed on the projective space over Q. -/
def fieldProjectivePoint {ι : Type} (v : ι → K) (hv : v ≠ 0) : Ambient ι where
  asHomogeneousIdeal := Ideal.homogeneousCore _ (RingHom.ker (aeval v).toRingHom)
  isPrime := (RingHom.ker_isPrime (aeval v).toRingHom).homogeneousCore
  not_irrelevant_le := by
    intro h
    apply hv
    funext i
    have hi := h (HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule ι ℚ)
      (by decide : 0 < 1) (show X i ∈ homogeneousSubmodule ι ℚ 1 from isHomogeneous_X ℚ i))
    have he := Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (aeval v).toRingHom) hi
    simpa [RingHom.mem_ker] using he

theorem fieldProjectivePoint_mem_iff {ι : Type} (v : ι → K) (hv : v ≠ 0)
    {f : MvPolynomial ι ℚ} {d : ℕ} (hf : f.IsHomogeneous d) :
    f ∈ (fieldProjectivePoint v hv).asHomogeneousIdeal ↔ aeval v f = 0 :=
  ⟨fun h => Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (aeval v).toRingHom) h,
    fun h => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d,hf⟩ h⟩

omit [NeZero n] in
theorem graphAffine_subst (x : Fin n → K) (f : MvPolynomial (Index n) ℚ) :
    aeval x (bind₁ (parametrization n) f) = aeval (affine x) f := by
  rw [aeval_bind₁,show (fun i => aeval x (parametrization n i)) = affine x from funext (graphAffine_eval x)]

omit [NeZero n] in
theorem fieldGraphPoint_mem (x : Fin n → K) (hx : affine x ≠ 0) :
    fieldProjectivePoint (affine x) hx ∈ locus (parametrization n) := by
  apply Ideal.homogeneousCore_mono
  intro f hf
  change aeval (affine x) f = 0
  rw [← graphAffine_subst, RingHom.mem_ker.mp hf,map_zero]

def fieldGraphPoint (x : Fin n → K) (hx : affine x ≠ 0) : scheme n :=
  ⟨fieldProjectivePoint (affine x) hx,fieldGraphPoint_mem x hx⟩

def fieldAmbientMap (x : Fin n → K) (k : Index n) (hk : affine x k ≠ 0) :
    fieldBase K ⟶ ambient n :=
  Spec.map (CommRingCat.ofHom (fractionEval k (aeval ((affine x k)⁻¹ • affine x)).toRingHom
    (by simp [hk]))) ≫ (ambientChartIso k).inv ≫
      (Proj.basicOpen (homogeneousSubmodule (Index n) ℚ) (X k)).ι

omit [NeZero n] in
theorem fieldAmbientMap_apply (x : Fin n → K) (k : Index n) (hk : affine x k ≠ 0)
    (q : fieldBase K) :
    fieldAmbientMap x k hk q = (fieldGraphPoint x (fun he => hk (congrFun he k))).val := by
  let v := affine x
  have hv : v ≠ 0 := fun he => hk (congrFun he k)
  let p : (Proj.basicOpen (homogeneousSubmodule (Index n) ℚ) (X k)).toScheme :=
    ⟨fieldProjectivePoint v hv, by
      change X k ∉ (fieldProjectivePoint v hv).asHomogeneousIdeal
      rw [fieldProjectivePoint_mem_iff v hv (isHomogeneous_X ℚ k)]
      simpa using hk⟩
  let φ := fractionEval k (aeval ((v k)⁻¹ • v)).toRingHom (by simp [v,hk])
  have he : Spec.map (CommRingCat.ofHom φ) q = (ambientChartIso k).hom p := by
    apply PrimeSpectrum.ext
    ext z
    obtain ⟨d,f,hf,rfl⟩ := HomogeneousLocalization.Away.mk_surjective (homogeneousSubmodule (Index n) ℚ)
      (pivot_mem k) z
    have hhom : f.IsHomogeneous d := by
      have h := (mem_homogeneousSubmodule _ _).mp hf
      simpa only [Nat.nsmul_eq_mul,mul_one] using h
    rw [fraction_mem_chartPrime k p d f hhom]
    change φ _ ∈ q.asIdeal ↔ f ∈ (fieldProjectivePoint v hv).asHomogeneousIdeal
    rw [fieldProjectivePoint_mem_iff _ _ hhom]
    have hq : q.asIdeal = ⊥ := by
      rcases Ideal.eq_bot_or_top q.asIdeal with h|h
      · exact h
      · exact (q.isPrime.ne_top h).elim
    rw [hq,Ideal.mem_bot,fractionEval_mk k _ _ _ _ hhom]
    change aeval ((v k)⁻¹ • v) f = 0 ↔ aeval v f = 0
    simp only [aeval_def,← eval_map]
    rw [Graph.eval_scale (hhom.map _)]
    exact mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hk))
  simp only [fieldAmbientMap,Scheme.Hom.comp_apply,he]
  change ((ambientChartIso k).inv ((ambientChartIso k).hom p)).val = _
  rw [← Scheme.Hom.comp_apply,Iso.hom_inv_id]
  rfl

omit [NeZero n] in
theorem fieldAmbientMap_ker (x : Fin n → K) (k : Index n) (hk : affine x k ≠ 0) :
    (embedding n).ker ≤ (fieldAmbientMap x k hk).ker := by
  let I := Scheme.IdealSheafData.vanishingIdeal (support n)
  change I.subschemeι.ker ≤ _
  rw [Scheme.IdealSheafData.ker_subschemeι]
  have he : (Scheme.IdealSheafData.vanishingIdeal (X := fieldBase K) ⊤) = ⊥ := by
    rw [Scheme.IdealSheafData.vanishingIdeal_top,Scheme.nilradical_eq_bot]
  rw [← Scheme.IdealSheafData.map_bot,← he,Scheme.IdealSheafData.map_vanishingIdeal]
  have h : TopologicalSpace.Closeds.closure
      (fieldAmbientMap x k hk '' (⊤ : TopologicalSpace.Closeds (fieldBase K))) ≤ support n := by
    apply TopologicalSpace.Closeds.closure_le.mpr
    rintro _ ⟨q,_,rfl⟩
    rw [fieldAmbientMap_apply]
    exact fieldGraphPoint_mem x (fun he => hk (congrFun he k))
  exact Scheme.IdealSheafData.gc.monotone_u h

def fieldGraphMorphism (x : Fin n → K) (hx : affine x ≠ 0) : fieldBase K ⟶ scheme n := by
  let k := (Function.ne_iff.mp hx).choose
  have hk : affine x k ≠ 0 := (Function.ne_iff.mp hx).choose_spec
  have := closedImmersion n
  exact IsClosedImmersion.lift (embedding n) (fieldAmbientMap x k hk) (fieldAmbientMap_ker x k hk)

omit [NeZero n] in
theorem fieldGraphMorphism_ambient (x : Fin n → K) (hx : affine x ≠ 0) :
    fieldGraphMorphism x hx ≫ embedding n =
      fieldAmbientMap x (Function.ne_iff.mp hx).choose (Function.ne_iff.mp hx).choose_spec := by
  have := closedImmersion n
  exact IsClosedImmersion.lift_fac _ _ _

omit [NeZero n] in
theorem fieldGraphMorphism_apply (x : Fin n → K) (hx : affine x ≠ 0) (q : fieldBase K) :
    fieldGraphMorphism x hx q = fieldGraphPoint x hx := by
  have := closedImmersion n
  apply (embedding n).isEmbedding.injective
  exact (congrArg (fun f : fieldBase K ⟶ ambient n => f q) (fieldGraphMorphism_ambient x hx)).trans
    (fieldAmbientMap_apply x _ _ q)

omit [NeZero n] in
theorem fieldGraphMorphism_over (x : Fin n → K) (hx : affine x ≠ 0) :
    fieldGraphMorphism x hx ≫ toSpec n = Spec.map (CommRingCat.ofHom (algebraMap ℚ K)) := by
  apply Spec.preimage_injective
  exact CommRingCat.hom_ext (RingHom.ext_rat _ _)

omit [NeZero n] in
/-- A nonzero polynomial on the original affine tuple space cuts out a
superset of the inverse image of any proper closed exceptional set. -/
theorem fieldGraph_exceptional_polynomial (Z : Set (scheme n)) (hZ : IsClosed Z) (hproper : Z ≠ Set.univ) :
    ∃ f : MvPolynomial (Fin n) K, f ≠ 0 ∧
      ∀ (x : Fin n → K) (hx : affine x ≠ 0), eval x f ≠ 0 → fieldGraphPoint x hx ∉ Z := by
  obtain ⟨p,hp⟩ : ∃ p : scheme n, p ∈ Zᶜ := Set.nonempty_compl.mpr hproper
  obtain ⟨g,d,hg,hpg,hsub⟩ := Parametrization.basic (parametrization n) hZ.isOpen_compl hp
  let f := bind₁ (parametrization n) g
  have hf : f ≠ 0 := by
    intro he
    exact hpg (p.property (Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d,hg⟩ he))
  refine ⟨MvPolynomial.map (algebraMap ℚ K) f,
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℚ K).injective)).mpr hf,?_⟩
  intro x hx he
  apply hsub
  intro hmem
  apply he
  rw [eval_map,← aeval_def,graphAffine_subst]
  exact (fieldProjectivePoint_mem_iff (affine x) hx hg).mp hmem

end SelmerRank
