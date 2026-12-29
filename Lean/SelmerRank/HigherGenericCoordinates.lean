import SelmerRank.HigherSpreadGraph

/-! Coordinate projections for a graph lift over an arbitrary function field. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph Parametrization
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] [CharZero K] {n : ℕ} [NeZero n]

theorem generic_chart_value (x : Fin n → K) {j : Index n} (hj : affine x j ≠ 0)
    (f : fieldBase K ⟶ scheme n) (hf : f ≫ embedding n = projectiveValue (affine x) j hj)
    (p : FieldAtlasLift (atlas n) f) :
    let k := (chartFrame p.index).key
    affine x k ≠ 0 ∧ ∀ l, p.eval (chartPull p.index (degreeZeroCoordinate k l)) =
      (affine x k)⁻¹ * affine x l := by
  intro k
  let i := p.index
  let y := Spec.map (CommRingCat.ofHom p.eval) (IsLocalRing.closedPoint K)
  have he : Spec.map (CommRingCat.ofHom p.eval) ≫ chartMap i = f := p.fac
  have hk : affine x k ≠ 0 := by
    have hp := chartMap_pivot i y
    change X k ∉ ((Spec.map (CommRingCat.ofHom p.eval) ≫ chartMap i ≫ embedding n)
      (IsLocalRing.closedPoint K)).asHomogeneousIdeal at hp
    erw [←Category.assoc,he,hf,generic_projective_apply,
      genericProjectivePoint_mem_iff _ _ (isHomogeneous_X ℚ _),aeval_X] at hp
    exact hp
  refine ⟨hk,fun l => ?_⟩
  have hm : Spec.map (CommRingCat.ofHom p.eval) ≫ Spec.map (CommRingCat.ofHom (chartPull i)) =
      Spec.map (CommRingCat.ofHom (fractionEval k (aeval ((affine x k)⁻¹ • affine x)).toRingHom (by simp [hk]))) := by
    apply (cancel_mono ((ambientChartIso k).inv ≫ (ambientPivotOpen k).1.ι)).mp
    erw [Category.assoc,chartPull_ambient,←Category.assoc,he,hf,projective_value_eq _ j k hj hk]
    rfl
  rw [←Spec.map_comp] at hm
  have hp := congrArg Spec.preimage hm
  rw [Spec.preimage_map,Spec.preimage_map] at hp
  have hh := ConcreteCategory.congr_hom hp (degreeZeroCoordinate k l)
  change p.eval (chartPull i (degreeZeroCoordinate k l)) =
    fractionEval k (aeval ((affine x k)⁻¹ • affine x)).toRingHom (by simp [hk]) (degreeZeroCoordinate k l) at hh
  rw [degreeZeroCoordinate,fractionEval_mk _ _ _ 1 _ (isHomogeneous_X ℚ _),
    AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X] at hh
  exact hh


theorem generic_factor_value (x : Fin n → K) {j : Index n} (hj : affine x j ≠ 0)
    (f : fieldBase K ⟶ scheme n) (hf : f ≫ embedding n = projectiveValue (affine x) j hj)
    (d : Factor n) (c : Coord n d) (hc : fieldFrameVector x d c ≠ 0) :
    f ≫ factorMap d = projectiveValue (fieldFrameVector x d) c hc := by
  let p := fieldAtlasLift (atlas n) f
  let k := (chartFrame p.index).key
  obtain ⟨hk,he⟩ := generic_chart_value x hj f hf p
  have hp := fieldFrameVector_pivot_ne x k hk d
  have hv : fieldSystemVector (factorSystem d) p =
      (fieldFrameVector x d (pack k d))⁻¹ • fieldFrameVector x d := by
    funext b
    change p.eval (chartPull p.index (degreeZeroCoordinate k (substitute k d b))) = _
    rw [he,Pi.smul_apply,smul_eq_mul]
    have hs := segre_replace x (fun _ => 1) (directions x) k d b
    change affine x (substitute k d b)*fieldFrameVector x d (pack k d) =
      affine x k*fieldFrameVector x d b at hs
    apply mul_right_cancel₀ hp
    rw [mul_assoc,hs,←mul_assoc,inv_mul_cancel₀ hk,one_mul]
    rw [mul_comm _ (fieldFrameVector x d (pack k d)),←mul_assoc,mul_inv_cancel₀ hp,one_mul]
  rw [←p.fac,Category.assoc]
  change Spec.map (CommRingCat.ofHom p.eval) ≫ (chartMap p.index ≫ factorMap d) = _
  erw [factor_map_chart d p.index]
  exact (projective_patch_value (factorSystem d) p _ hp hv).trans
    (projective_value_eq _ _ _ hp hc)


theorem generic_tuple_value (x : Fin n → K) {j : Index n} (hj : affine x j ≠ 0)
    (f : fieldBase K ⟶ scheme n) (hf : f ≫ embedding n = projectiveValue (affine x) j hj)
    (a : Fin n) :
    f ≫ (graphTuple n).left ≫ (Limits.Pi.π (fun _ : Fin n => projectiveFactorSpace Bool) a).left =
      projectiveValue (fun c : Bool => if c then x a else 1) false one_ne_zero := by
  rw [graph_tuple_projection]
  exact generic_factor_value x hj f hf (.inl a) false one_ne_zero

variable {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T]

omit [NeZero n] in
theorem tuple_morphism_ext (s t : T ⟶ (tupleSpace n).left) (h : s ≫ (tupleSpace n).hom =
    t ≫ (tupleSpace n).hom) (he : genericMap T ≫ s = genericMap T ≫ t) : s = t := by
  let a := Over.mk (s ≫ (tupleSpace n).hom)
  let u : a ⟶ tupleSpace n := Over.homMk s rfl
  let v : a ⟶ tupleSpace n := Over.homMk t h.symm
  have e : u = v := by
    apply Limits.Pi.hom_ext
    intro i
    apply Over.OverMorphism.ext
    let p := Limits.Pi.π (fun _ : Fin n => projectiveFactorSpace Bool) i
    let q : (tupleSpace n).left ⟶ Proj (homogeneousSubmodule Bool ℚ) := p.left
    change s ≫ q = t ≫ q
    let : IsProper (projection Bool) := projection_proper Bool
    let : IsDominant (genericMap T) := generic_map_dominant T
    apply ext_of_isDominant_of_isSeparated (projection Bool) _ (genericMap T)
    · rw [←Category.assoc,←Category.assoc,he]
    · rw [Category.assoc,Category.assoc,show q ≫ projection Bool = (tupleSpace n).hom from p.w,h]
  exact congrArg (fun b : a ⟶ tupleSpace n => b.left) e


omit [NeZero n] in
theorem tuple_projection_ext {X : Scheme.{0}} (s t : X ⟶ (tupleSpace n).left)
    (h : s ≫ (tupleSpace n).hom = t ≫ (tupleSpace n).hom)
    (he : ∀ i : Fin n, s ≫ (Limits.Pi.π (fun _ : Fin n => projectiveFactorSpace Bool) i).left =
      t ≫ (Limits.Pi.π (fun _ : Fin n => projectiveFactorSpace Bool) i).left) : s = t := by
  let a := Over.mk (s ≫ (tupleSpace n).hom)
  let u : a ⟶ tupleSpace n := Over.homMk s rfl
  let v : a ⟶ tupleSpace n := Over.homMk t h.symm
  have e : u = v := Limits.Pi.hom_ext _ _ fun i => Over.OverMorphism.ext (he i)
  exact congrArg (fun b : a ⟶ tupleSpace n => b.left) e

theorem principal_tuple_lift [CharZero T.functionField] (ρ : T ⟶ (tupleSpace n).left)
    (x : Fin n → T.functionField) (h : ∀ t : T, LocalPrincipalTuple x t)
    (j : Index n) (hj : affine x j ≠ 0)
    (hρ : ∀ a : Fin n, genericMap T ≫ ρ ≫
      (Limits.Pi.π (fun _ : Fin n => projectiveFactorSpace Bool) a).left =
      projectiveValue (fun c : Bool => if c then x a else 1) false one_ne_zero) :
    ∃! f : T ⟶ scheme n, f ≫ (graphTuple n).left = ρ ∧
      genericMap T ≫ f ≫ embedding n = projectiveValue (affine x) j hj := by
  let π := ρ ≫ (tupleSpace n).hom
  obtain ⟨f,⟨hf,hg⟩,hu⟩ := principal_graph_extension π x h j hj
  have hs : (f ≫ (graphTuple n).left) ≫ (tupleSpace n).hom = π := by
    rw [Category.assoc,show (graphTuple n).left ≫ (tupleSpace n).hom = toSpec n from (graphTuple n).w,hf]
  refine ⟨f,⟨?_,hg⟩,fun g hd => hu g ⟨?_,hd.2⟩⟩
  · apply tuple_morphism_ext _ _ hs
    apply tuple_projection_ext
    · rw [Category.assoc,Category.assoc (genericMap T) ρ,hs]
    · intro a
      rw [Category.assoc,Category.assoc (genericMap T) ρ,hρ,←Category.assoc]
      exact generic_tuple_value x hj (genericMap T ≫ f) ((Category.assoc _ _ _).trans hg) a
  · rw [← show (graphTuple n).left ≫ (tupleSpace n).hom = toSpec n from (graphTuple n).w,
      ←Category.assoc,hd.1]

end SelmerRank.HigherRecord
