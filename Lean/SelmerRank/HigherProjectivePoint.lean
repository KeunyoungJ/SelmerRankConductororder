import SelmerRank.HigherAtlasProjective
import SelmerRank.GraphFieldHeight

/-! The maps from the graph to the projective factors evaluated at a
field point, including the four systems of directions. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph Parametrization
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] [CharZero K] {C : Type}

def projectiveValue (v : C → K) (k : C) (hk : v k ≠ 0) :
    fieldBase K ⟶ Proj (homogeneousSubmodule C ℚ) :=
  Spec.map (CommRingCat.ofHom (fractionEval k (aeval ((v k)⁻¹ • v)).toRingHom
    (by simp [hk]))) ≫ Proj.awayι _ (X k) (pivot_mem k) Nat.zero_lt_one

theorem projective_value_eq (v : C → K) (k l : C) (hk : v k ≠ 0) (hl : v l ≠ 0) :
    projectiveValue v k hk = projectiveValue v l hl :=
  atlas_projective_glue v k l hk hl

variable {W : Scheme.{0}} {F : Type} [Field F] {I : Type} {n : ℕ}
    {A : CartierAtlas W F I n} {P : fieldBase K ⟶ W}


theorem projective_patch_value (L : A.System C) (p : FieldAtlasLift A P)
    (v : C → K) (hk : v (L.pivot p.index) ≠ 0)
    (hv : fieldSystemVector L p = (v (L.pivot p.index))⁻¹ • v) :
    Spec.map (CommRingCat.ofHom p.eval) ≫ projectivePatch A L p.index =
      projectiveValue v (L.pivot p.index) hk := by
  rw [projectivePatch,projectiveValue,←Category.assoc,←Spec.map_comp,←CommRingCat.ofHom_comp]
  have h : (p.eval).comp (aeval (R := ℚ) (L.entry p.index)).toRingHom =
      (aeval (R := ℚ) ((v (L.pivot p.index))⁻¹ • v)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (RingHom.ext_rat
        (((p.eval).comp (aeval (R := ℚ) (L.entry p.index)).toRingHom).comp MvPolynomial.C)
        ((aeval (R := ℚ) ((v (L.pivot p.index))⁻¹ • v)).toRingHom.comp MvPolynomial.C)) a
    · intro c
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X]
      exact congrFun hv c
  have he : (p.eval).comp (fractionEval (L.pivot p.index) (aeval (R := ℚ) (L.entry p.index)).toRingHom
      (by simp)) = fractionEval (L.pivot p.index) (aeval ((v (L.pivot p.index))⁻¹ •
        v)).toRingHom (by simp [hk]) := by
    ext z
    obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective (homogeneousSubmodule C ℚ) (pivot_mem _) z
    have hhom : f.IsHomogeneous d := by
      have ht := (mem_homogeneousSubmodule _ _).mp hf
      simpa only [Nat.nsmul_eq_mul,mul_one] using ht
    rw [RingHom.comp_apply,fractionEval_mk _ _ _ _ _ hhom,fractionEval_mk _ _ _ _ _ hhom]
    exact DFunLike.congr_fun h f
  rw [he]


theorem projective_value_over (v : C → K) (k : C) (hk : v k ≠ 0) :
    projectiveValue v k hk ≫ projection C = Spec.map (CommRingCat.ofHom (algebraMap ℚ K)) := by
  apply Spec.preimage_injective
  exact CommRingCat.hom_ext (RingHom.ext_rat _ _)

variable [NumberField K] [NeZero n]

def factorMap (d : Factor n) : scheme n ⟶ Proj (homogeneousSubmodule (Coord n d) ℚ) :=
  (atlas_projective (atlas n) (factorSystem d) (toSpec n)).exists.choose

theorem factor_map_chart (d : Factor n) (i : SchemeChartIndex n) :
    chartMap i ≫ factorMap d = projectivePatch (atlas n) (factorSystem d) i :=
  (atlas_projective (atlas n) (factorSystem d) (toSpec n)).exists.choose_spec i

theorem factor_map_over (d : Factor n) :
    factorMap d ≫ projection (Coord n d) = toSpec n := by
  apply (atlasCover (atlas n)).hom_ext
  intro (i : SchemeChartIndex n)
  rw [←Category.assoc]
  change (chartMap i ≫ factorMap d) ≫ projection (Coord n d) = chartMap i ≫ toSpec n
  rw [factor_map_chart]
  apply Spec.preimage_injective
  exact CommRingCat.hom_ext (RingHom.ext_rat _ _)

theorem factor_map_value (x : Fin n → K) (hx : affine x ≠ 0) (d : Factor n)
    (k : Coord n d) (hk : fieldFrameVector x d k ≠ 0) :
    fieldGraphMorphism x hx ≫ factorMap d = projectiveValue (fieldFrameVector x d) k hk := by
  let p := fieldAtlasLift (atlas n) (fieldGraphMorphism x hx)
  have hp := fieldFrameVector_pivot_ne x _ (fieldChart_key x hx p) d
  rw [←p.fac,Category.assoc]
  change Spec.map (CommRingCat.ofHom p.eval) ≫ (chartMap p.index ≫ factorMap d) = _
  erw [factor_map_chart d p.index]
  exact (projective_patch_value (factorSystem d) p _ hp (fieldChart_factor x hx p d)).trans
    (projective_value_eq _ _ _ hp hk)

theorem coordinate_map_value (x : Fin n → K) (hx : affine x ≠ 0) (a : Fin n) :
    fieldGraphMorphism x hx ≫ coordinateMap n a =
      projectiveValue (fun c : Bool => if c then x a else 1) false one_ne_zero :=
  factor_map_value x hx (.inl a) false one_ne_zero

def projectiveFactorSpace (C : Type) : Over rationalBase := Over.mk (projection C)

abbrev graphFactorProduct (n : ℕ) : Over rationalBase :=
  ∏ᶜ (fun d : Factor n => projectiveFactorSpace (Coord n d))

def graphFactorMap (n : ℕ) [NeZero n] : Over.mk (toSpec n) ⟶ graphFactorProduct n :=
  Limits.Pi.lift fun d => Over.homMk (factorMap d) (factor_map_over d)

theorem graph_factor_projection (d : Factor n) :
    (graphFactorMap n).left ≫ (Limits.Pi.π (fun e : Factor n =>
      projectiveFactorSpace (Coord n e)) d).left = factorMap d :=
  by
    let F := fun e : Factor n => projectiveFactorSpace (Coord n e)
    let p : ∀ e, Over.mk (toSpec n) ⟶ F e :=
      fun e => Over.homMk (factorMap e) (factor_map_over e)
    have h := Limits.Pi.lift_comp_π p d
    exact congrArg (fun f : Over.mk (toSpec n) ⟶ F d => f.left) h


abbrev tupleSpace (n : ℕ) : Over rationalBase :=
  ∏ᶜ (fun _ : Fin n => projectiveFactorSpace Bool)

def tupleProjection (n : ℕ) : graphFactorProduct n ⟶ tupleSpace n :=
  Limits.Pi.lift fun a => Limits.Pi.π (fun d : Factor n => projectiveFactorSpace (Coord n d)) (.inl a)

def graphTuple (n : ℕ) [NeZero n] : Over.mk (toSpec n) ⟶ tupleSpace n :=
  graphFactorMap n ≫ tupleProjection n

theorem graph_tuple_projection (a : Fin n) :
    (graphTuple n).left ≫ (Limits.Pi.π (fun _ : Fin n => projectiveFactorSpace Bool) a).left =
      coordinateMap n a := by
  have h : graphTuple n ≫ Limits.Pi.π (fun _ : Fin n => projectiveFactorSpace Bool) a =
      graphFactorMap n ≫ Limits.Pi.π (fun d : Factor n => projectiveFactorSpace (Coord n d)) (.inl a) := by
    unfold graphTuple tupleProjection
    rw [Category.assoc,Limits.Pi.lift_comp_π]
  exact (congrArg (fun f : Over.mk (toSpec n) ⟶ projectiveFactorSpace Bool => f.left) h).trans
    (graph_factor_projection (.inl a))

theorem graph_tuple_value (x : Fin n → K) (hx : affine x ≠ 0) (a : Fin n) :
    fieldGraphMorphism x hx ≫ (graphTuple n).left ≫
      (Limits.Pi.π (fun _ : Fin n => projectiveFactorSpace Bool) a).left =
      projectiveValue (fun c : Bool => if c then x a else 1) false one_ne_zero := by
  rw [graph_tuple_projection]
  exact coordinate_map_value x hx a

end SelmerRank.HigherRecord
