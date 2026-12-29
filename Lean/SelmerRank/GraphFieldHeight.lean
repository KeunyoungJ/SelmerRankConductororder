import SelmerRank.GraphFieldGluing

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped Classical

namespace SelmerRank

open Conductor.Diagonal Conductor.Diagonal.Graph Conductor.Diagonal.Parametrization
attribute [local instance] MvPolynomial.gradedAlgebra

section Atlas

variable {W : Scheme.{0}} {F K : Type} [Field F] [Field K] {I : Type} {n : ℕ}
    (A : CartierAtlas W F I n)

/-- A field-valued point and one of its affine chart representations.
The base field of the point may differ from the base of the model. -/
structure FieldAtlasLift (P : fieldBase K ⟶ W) where
  index : I
  eval : A.RingAt index →+* K
  fac : Spec.map (CommRingCat.ofHom eval) ≫ A.incl index = P

theorem fieldAtlasLift_exists (P : fieldBase K ⟶ W) : Nonempty (FieldAtlasLift A P) := by
  obtain ⟨i,hi⟩ := A.cover (P (IsLocalRing.closedPoint K))
  have : IsOpenImmersion (A.incl i) := A.immersion i
  have h : Set.range P ⊆ Set.range (A.incl i) := by
    rintro _ ⟨q,rfl⟩
    rwa [Subsingleton.elim q (IsLocalRing.closedPoint K)]
  let f := IsOpenImmersion.lift (A.incl i) P h
  refine ⟨i,(Spec.preimage f).hom,?_⟩
  change Spec.map (Spec.preimage f) ≫ _ = _
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

def fieldAtlasLift (P : fieldBase K ⟶ W) : FieldAtlasLift A P :=
  Classical.choice (fieldAtlasLift_exists A P)

variable {A} {P : fieldBase K ⟶ W} {C : Type} (L : A.System C)

def fieldSystemVector (p : FieldAtlasLift A P) : C → K := fun c => p.eval (L.entry p.index c)

theorem fieldSystemVector_pivot (p : FieldAtlasLift A P) :
    fieldSystemVector L p (L.pivot p.index) = 1 := by
  simp [fieldSystemVector,CartierAtlas.System.entry_pivot]

theorem fieldSystemVector_ne (p : FieldAtlasLift A P) : fieldSystemVector L p ≠ 0 := by
  intro h
  have hh := fieldSystemVector_pivot L p
  rw [h,Pi.zero_apply] at hh
  exact zero_ne_one hh

theorem fieldSystemVector_change (p q : FieldAtlasLift A P) :
    fieldSystemVector L p (L.pivot q.index) • fieldSystemVector L q = fieldSystemVector L p := by
  funext c
  have h := L.compatible _ _ (p.fac.trans q.fac.symm) c
  rw [A.read_Spec,A.read_Spec,A.read_Spec,← map_mul] at h
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv).1 h

variable [NumberField K] [Finite C]

def fieldSystemHeight (P : fieldBase K ⟶ W) : ℝ :=
    Height.logHeight (fieldSystemVector L (fieldAtlasLift A P))

theorem fieldSystemHeight_eq (p : FieldAtlasLift A P) :
    fieldSystemHeight L P = Height.logHeight (fieldSystemVector L p) := by
  unfold fieldSystemHeight
  rw [← fieldSystemVector_change L (fieldAtlasLift A P) p]
  have h : fieldSystemVector L (fieldAtlasLift A P) (L.pivot p.index) ≠ 0 := by
    intro he
    have h := fieldSystemVector_change L (fieldAtlasLift A P) p
    rw [he,zero_smul] at h
    exact fieldSystemVector_ne L _ h.symm
  exact Height.logHeight_smul_eq_logHeight _ h

variable {D : Type} [Fintype D] {B : D → Type} [∀ d, Finite (B d)]
    (L' : A.Presentation D B)

def fieldPresentationHeight (P : fieldBase K ⟶ W) : ℝ :=
  ∑ d, (L'.weight d:ℝ)*fieldSystemHeight (L'.family d) P

def fieldDifferenceHeight (L : A.Difference) (P : fieldBase K ⟶ W) : ℝ :=
  fieldSystemHeight L.pos P - fieldSystemHeight L.neg P

theorem fieldSegreHeight (M : ∀ d, A.System (B d)) (P : fieldBase K ⟶ W) :
    fieldSystemHeight (CartierAtlas.System.segre M) P = ∑ d, fieldSystemHeight (M d) P := by
  let p := fieldAtlasLift A P
  simp_rw [fieldSystemHeight_eq _ p]
  have he : fieldSystemVector (CartierAtlas.System.segre M) p = fun c => ∏ d, fieldSystemVector (M d) p (c d) := by
    funext c
    simp [fieldSystemVector,CartierAtlas.System.segre]
  rw [he,Height.logHeight_fun_prod_eq (fun d => fieldSystemVector_ne (M d) p)]

theorem fieldPositivePartHeight (m : D → ℕ) (P : fieldBase K ⟶ W) :
    fieldSystemHeight (L'.positivePart m) P = ∑ d, (m d:ℝ)*fieldSystemHeight (L'.family d) P := by
  rw [CartierAtlas.Presentation.positivePart,fieldSegreHeight,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro d _
  change (∑ _ : Fin (m d), fieldSystemHeight (L'.family d) P) = _
  simp [Finset.sum_const,nsmul_eq_mul]

theorem fieldDifferenceHeight_eq (P : fieldBase K ⟶ W) :
    fieldDifferenceHeight L'.difference P = fieldPresentationHeight L' P := by
  rw [fieldDifferenceHeight,CartierAtlas.Presentation.difference]
  simp only [fieldPositivePartHeight,fieldPresentationHeight,← Finset.sum_sub_distrib,← sub_mul]
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  exact_mod_cast (show (L'.weight d).toNat-((-L'.weight d).toNat:ℤ) = L'.weight d by omega)

end Atlas

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]

def fieldFrameVector (x : Fin n → K) (d : Factor n) : Coord n d → K :=
  factorValue x (fun _ => 1) (directions x) d

omit [NumberField K] [NeZero n] in
theorem fieldFrameVector_pivot_ne (x : Fin n → K) (k : Index n) (hk : affine x k ≠ 0)
    (d : Factor n) : fieldFrameVector x d (pack k d) ≠ 0 := by
  have he : affine x k = ∏ d, fieldFrameVector x d (pack k d) := by
    simpa only [unpack_pack,affine,fieldFrameVector] using segre_factor x (fun _ => 1) (directions x) (pack k)
  rw [he] at hk
  exact Finset.prod_ne_zero_iff.mp hk d (Finset.mem_univ _)

theorem fieldChart_key (x : Fin n → K) (hx : affine x ≠ 0)
    (p : FieldAtlasLift (atlas n) (fieldGraphMorphism x hx)) :
    affine x (chartFrame p.index).key ≠ 0 := by
  let i := p.index
  let k := (chartFrame i).key
  let y := Spec.map (CommRingCat.ofHom p.eval) (IsLocalRing.closedPoint K)
  have he : chartMap i y = fieldGraphPoint x hx := by
    rw [← fieldGraphMorphism_apply x hx (IsLocalRing.closedPoint K)]
    exact congrArg (fun f : fieldBase K ⟶ scheme n => f (IsLocalRing.closedPoint K)) p.fac
  have hp := chartMap_pivot i y
  rw [he] at hp
  change X k ∉ (fieldProjectivePoint (affine x) hx).asHomogeneousIdeal at hp
  rwa [fieldProjectivePoint_mem_iff _ hx (isHomogeneous_X ℚ _),aeval_X] at hp

theorem fieldChart_pull_eval (x : Fin n → K) (hx : affine x ≠ 0)
    (p : FieldAtlasLift (atlas n) (fieldGraphMorphism x hx)) (l : Index n) :
    p.eval (chartPull p.index (degreeZeroCoordinate (chartFrame p.index).key l)) =
      (affine x (chartFrame p.index).key)⁻¹ * affine x l := by
  let i := p.index
  let k := (chartFrame i).key
  have hk : affine x k ≠ 0 := fieldChart_key x hx p
  have he : Spec.map (CommRingCat.ofHom p.eval) ≫ chartMap i = fieldGraphMorphism x hx := p.fac
  have hm : Spec.map (CommRingCat.ofHom p.eval) ≫ Spec.map (CommRingCat.ofHom (chartPull i)) =
      Spec.map (CommRingCat.ofHom (fractionEval k (aeval ((affine x k)⁻¹ • affine x)).toRingHom (by simp [hk]))) := by
    apply (cancel_mono ((ambientChartIso k).inv ≫ (ambientPivotOpen k).1.ι)).mp
    erw [Category.assoc,chartPull_ambient,← Category.assoc,he,fieldGraphMorphism_ambient_at x hx k hk]
    rfl
  rw [← Spec.map_comp] at hm
  have hp := congrArg Spec.preimage hm
  rw [Spec.preimage_map,Spec.preimage_map] at hp
  have hh := ConcreteCategory.congr_hom hp (degreeZeroCoordinate k l)
  change p.eval (chartPull i (degreeZeroCoordinate k l)) =
    fractionEval k (aeval ((affine x k)⁻¹ • affine x)).toRingHom (by simp [hk]) (degreeZeroCoordinate k l) at hh
  rw [degreeZeroCoordinate,fractionEval_mk _ _ _ 1 _ (isHomogeneous_X ℚ _),AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X] at hh
  exact hh

theorem fieldChart_factor (x : Fin n → K) (hx : affine x ≠ 0)
    (p : FieldAtlasLift (atlas n) (fieldGraphMorphism x hx)) (d : Factor n) :
    fieldSystemVector (factorSystem d) p =
      (fieldFrameVector x d (pack (chartFrame p.index).key d))⁻¹ • fieldFrameVector x d := by
  funext c
  let k := (chartFrame p.index).key
  have hk := fieldChart_key x hx p
  have hp := fieldFrameVector_pivot_ne x k hk d
  change p.eval (chartPull p.index (degreeZeroCoordinate k (substitute k d c))) = _
  rw [fieldChart_pull_eval,Pi.smul_apply,smul_eq_mul]
  have he := segre_replace x (fun _ => 1) (directions x) k d c
  change affine x (substitute k d c)*fieldFrameVector x d (pack k d) = affine x k*fieldFrameVector x d c at he
  apply mul_right_cancel₀ hp
  rw [mul_assoc,he,← mul_assoc,inv_mul_cancel₀ hk,one_mul]
  change fieldFrameVector x d c = (fieldFrameVector x d (pack k d))⁻¹ *
    fieldFrameVector x d c * fieldFrameVector x d (pack k d)
  rw [mul_comm _ (fieldFrameVector x d (pack k d)),← mul_assoc,mul_inv_cancel₀ hp,one_mul]

theorem fieldFactorHeight (x : Fin n → K) (hx : affine x ≠ 0) (d : Factor n) :
    fieldSystemHeight (factorSystem d) (fieldGraphMorphism x hx) = Height.logHeight (fieldFrameVector x d) := by
  let p := fieldAtlasLift (atlas n) (fieldGraphMorphism x hx)
  rw [fieldSystemHeight_eq _ p,fieldChart_factor]
  exact Height.logHeight_smul_eq_logHeight _ (inv_ne_zero (fieldFrameVector_pivot_ne x _ (fieldChart_key x hx p) d))

omit [NeZero n] in
theorem fieldBaseFactorHeight (x : Fin n → K) (i : Fin n) :
    Height.logHeight (fieldFrameVector x (.inl i)) = Height.logHeight₁ (x i) := by
  let e : Fin 2 ≃ Bool := ⟨fun j => j == 0,fun b => if b then 0 else 1,
    by intro j; fin_cases j <;> decide,by intro b; cases b <;> decide⟩
  rw [← Height.logHeight_comp_equiv e,Height.logHeight₁_eq_logHeight]
  congr 1
  funext j
  fin_cases j <;> simp [e,fieldFrameVector,factorValue]

theorem fieldWeight_height (w : ProjectiveWeight) (x : Fin n → K) (hx : affine x ≠ 0) :
    fieldDifferenceHeight (w.bundle n).difference (fieldGraphMorphism x hx) =
      w.base * graphBaseHeight x +
      w.lines * (Height.logHeight (lines x x) + Height.logHeight (lines x 1) + Height.logHeight (lines x (fun i => x i-1))) +
      w.minor * Height.logHeight (minors x) := by
  rw [fieldDifferenceHeight_eq,fieldPresentationHeight]
  simp only [ProjectiveWeight.bundle,fieldFactorHeight,Fintype.sum_sum_type]
  have hu : (Finset.univ : Finset DirectionFactor) = {.zero,.pole,.one,.diagonal} := rfl
  simp only [ProjectiveWeight.exponent,graphBaseHeight]
  rw [← Finset.mul_sum]
  have hbase : (∑ i : Fin n, Height.logHeight (fieldFrameVector x (.inl i))) = ∑ i, Height.logHeight₁ (x i) :=
    Finset.sum_congr rfl (fun i _ => fieldBaseFactorHeight x i)
  rw [hbase]
  simp [hu,fieldFrameVector,factorValue,directions,Pi.one_def]
  ring

theorem fieldLogWeight_height (hn : 2 ≤ n) (x : Fin n → K) (hx : affine x ≠ 0) :
    fieldDifferenceHeight ((logWeight n).bundle n).difference (fieldGraphMorphism x hx) =
      graphLogHeight x := by
  rw [fieldWeight_height,logWeight_formula hn]
  simp [graphLogHeight,graphExceptionalHeight]
  ring

theorem fieldBaseWeight_height (x : Fin n → K) (hx : affine x ≠ 0) :
    fieldDifferenceHeight (baseWeight.bundle n).difference (fieldGraphMorphism x hx) =
      graphBaseHeight x := by
  rw [fieldWeight_height]
  simp [baseWeight]

end SelmerRank
