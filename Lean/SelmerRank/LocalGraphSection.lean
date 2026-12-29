import SelmerRank.IntegralGraphChart
import SelmerRank.LocalGraphFrames

set_option autoImplicit false
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory MvPolynomial
open scoped NumberField Classical

namespace SelmerRank

open Conductor.Diagonal Conductor.Diagonal.Graph Conductor.Diagonal.Parametrization
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem localGraph_eval_zero (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0)
    (f : MvPolynomial (Index n) ℤ) {d : ℕ} (hd : f.IsHomogeneous d) (hf : f ∈ integralIdeal n) :
    eval₂Hom (Int.castRingHom (PrimeValuationRing v)) (localGraphCoordinates v x hx) f = 0 := by
  apply (show Function.Injective (fun a : PrimeValuationRing v => (a:K)) from Subtype.val_injective)
  change (v.valuation K).valuationSubring.subtype
    (eval₂ (Int.castRingHom (PrimeValuationRing v)) (localGraphCoordinates v x hx) f) = _
  rw [eval₂_comp_left]
  change _ = (0:K)
  have he : ((v.valuation K).valuationSubring.subtype.comp (Int.castRingHom (PrimeValuationRing v))) =
      Int.castRingHom K := RingHom.ext_int _ _
  rw [he,show (Int.castRingHom K) = (algebraMap ℚ K).comp (Int.castRingHom ℚ) from (RingHom.ext_int _ _)]
  rw [← eval₂_map,← aeval_def]
  have h := localGraphCoordinates_normalized v x hx
  change aeval (fun l => (localGraphCoordinates v x hx l : K))
    (MvPolynomial.map (Int.castRingHom ℚ) f) = 0
  rw [h.2]
  simp only [aeval_def,← eval_map]
  rw [Graph.eval_scale ((hd.map (Int.castRingHom ℚ)).map (algebraMap ℚ K))]
  have hm : aeval (affine x) (MvPolynomial.map (Int.castRingHom ℚ) f) = 0 := by
    rw [← graphAffine_subst]
    have hh : MvPolynomial.map (Int.castRingHom ℚ) f ∈ (equations (parametrization n)).toIdeal := hf
    have hz := Ideal.toIdeal_homogeneousCore_le _ _ hh
    rw [RingHom.mem_ker.mp hz,map_zero]
  change _ * eval (affine x) _ = 0
  rw [eval_map,← aeval_def,hm,mul_zero]

def localGraphAmbientSection (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) :
    fieldBase (PrimeValuationRing v) ⟶ integralAmbient n :=
  integralProjectiveMap (localGraphCoordinates v x hx) (localGraphPivot v x hx)
    (localGraphCoordinates_pivot v x hx)

theorem localGraphAmbientSection_ker (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) :
    (integralEmbedding n).ker ≤ (localGraphAmbientSection v x hx).ker := by
  let I := Scheme.IdealSheafData.vanishingIdeal (integralSupport n)
  change I.subschemeι.ker ≤ _
  rw [Scheme.IdealSheafData.ker_subschemeι]
  have hred : Scheme.IdealSheafData.vanishingIdeal (X := fieldBase (PrimeValuationRing v)) ⊤ = ⊥ := by
    rw [Scheme.IdealSheafData.vanishingIdeal_top,Scheme.nilradical_eq_bot]
  rw [← Scheme.IdealSheafData.map_bot,← hred,Scheme.IdealSheafData.map_vanishingIdeal]
  apply Scheme.IdealSheafData.gc.monotone_u
  apply TopologicalSpace.Closeds.closure_le.mpr
  rintro _ ⟨p,_,rfl⟩
  intro f hf
  apply (mem_iff_homogeneousComponent_mem
    (localGraphAmbientSection v x hx p).asHomogeneousIdeal.isHomogeneous f).mpr
  intro d
  have hm := (mem_iff_homogeneousComponent_mem (integralIdeal n).isHomogeneous f).mp hf d
  apply (integralProjectiveMap_mem (localGraphCoordinates v x hx) (localGraphPivot v x hx)
    (localGraphCoordinates_pivot v x hx) p (homogeneousComponent_isHomogeneous d f)).mpr
  rw [localGraph_eval_zero v x hx _ (homogeneousComponent_isHomogeneous d f) hm]
  exact p.asIdeal.zero_mem

def localGraphSection (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) :
    fieldBase (PrimeValuationRing v) ⟶ integralScheme n := by
  let : IsClosedImmersion (integralEmbedding n) :=
    inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.vanishingIdeal (integralSupport n)).subschemeι)
  exact IsClosedImmersion.lift (integralEmbedding n) (localGraphAmbientSection v x hx)
    (localGraphAmbientSection_ker v x hx)

theorem localGraphSection_ambient (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) :
    localGraphSection v x hx ≫ integralEmbedding n = localGraphAmbientSection v x hx := by
  let : IsClosedImmersion (integralEmbedding n) :=
    inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.vanishingIdeal (integralSupport n)).subschemeι)
  exact IsClosedImmersion.lift_fac _ _ _

theorem localGraphSection_over (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) :
    localGraphSection v x hx ≫ integralToSpec n =
      Spec.map (CommRingCat.ofHom (Int.castRingHom (PrimeValuationRing v))) := by
  apply Spec.preimage_injective
  exact CommRingCat.hom_ext (RingHom.ext_int _ _)

def localGraphGeneric (v : FinitePrime K) : fieldBase K ⟶ fieldBase (PrimeValuationRing v) :=
  Spec.map (CommRingCat.ofHom (v.valuation K).valuationSubring.subtype)

theorem localGraphSection_generic (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) :
    localGraphGeneric v ≫ localGraphSection v x hx = fieldGraphMorphism x hx ≫ genericEmbedding n := by
  let k := localGraphPivot v x hx
  have hk := (localGraphCoordinates_normalized v x hx).1
  let : IsClosedImmersion (integralEmbedding n) :=
    inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.vanishingIdeal (integralSupport n)).subschemeι)
  apply (cancel_mono (integralEmbedding n)).mp
  rw [Category.assoc,Category.assoc,localGraphSection_ambient,genericEmbedding_ambient,
    ← Category.assoc (fieldGraphMorphism x hx),fieldGraphMorphism_ambient_at x hx k hk,
    fieldAmbientMap_integral]
  unfold localGraphGeneric localGraphAmbientSection integralProjectiveMap
  rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,integralFractionEval_map]
  have he : (v.valuation K).valuationSubring.subtype ∘ localGraphCoordinates v x hx =
      (affine x k)⁻¹ • affine x := (localGraphCoordinates_normalized v x hx).2
  have hmap (z : Index n → K) (hz : z k = 1) :
      Spec.map (CommRingCat.ofHom (integralFractionEval z k hz)) ≫
        Proj.awayι _ (X k) (intPivot_mem k) Nat.zero_lt_one =
      integralProjectiveMap z k hz := rfl
  rw [hmap]
  congr 1

theorem localGraphSection_contact (v : FinitePrime K) (x : Fin n → K)
    (hx : affine x ≠ 0) (hreg : ∀ i, x i ≠ 0 ∧ x i ≠ 1) :
    localGraphSection v x hx (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈
      Set.range (integralBoundaryIdeal n).subschemeι ↔
      ∃ i, v ∈ markedRadicalSupport (x i) := by
  rw [integralBoundary_range,integralBoundary,Set.mem_iUnion,← localGraphCoordinates_contact v x hx hreg]
  let p := IsLocalRing.closedPoint (PrimeValuationRing v)
  have he := congrArg (fun f : fieldBase (PrimeValuationRing v) ⟶ integralAmbient n => f p)
    (localGraphSection_ambient v x hx)
  change (integralEmbedding n) (localGraphSection v x hx p) = localGraphAmbientSection v x hx p at he
  apply exists_congr
  intro i
  change Set.range (integralCubic i) ⊆
    ((integralEmbedding n) (localGraphSection v x hx p)).asHomogeneousIdeal ↔ _
  rw [he,Set.range_subset_iff]
  apply forall_congr'
  intro l
  refine (integralProjectiveMap_mem (localGraphCoordinates v x hx) (localGraphPivot v x hx)
    (localGraphCoordinates_pivot v x hx) p (integralCubic_homogeneous i l)).trans ?_
  change _ ∈ IsLocalRing.maximalIdeal (PrimeValuationRing v) ↔ _
  rw [← IsLocalRing.residue_eq_zero_iff]
  simp [integralCubic,test,map_mul,map_sub,eval₂Hom_X',Function.comp_apply]

theorem localGraphSection_unique (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0)
    (s : fieldBase (PrimeValuationRing v) ⟶ integralScheme n)
    (hs : s ≫ integralToSpec n = Spec.map (CommRingCat.ofHom (Int.castRingHom (PrimeValuationRing v))))
    (hg : localGraphGeneric v ≫ s = fieldGraphMorphism x hx ≫ genericEmbedding n) :
    s = localGraphSection v x hx := by
  let : IsProper (integralToSpec n) := integral_proper n
  let : IsDominant (localGraphGeneric v) := (isDominant_iff _).mpr (by
    change DenseRange (PrimeSpectrum.comap ((v.valuation K).valuationSubring.subtype))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]
    exact bot_le)
  exact ext_of_isDominant_of_isSeparated (integralToSpec n)
    (hs.trans (localGraphSection_over v x hx).symm) (localGraphGeneric v)
    (hg.trans (localGraphSection_generic v x hx).symm)

end SelmerRank
