import SelmerRank.HigherGenericRatio

/-! The ideal sheaves pulled back from all four centers are locally
principal with nonzero generators on the graph. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
open Scheme.IdealSheafData
open MvPolynomial Parametrization
attribute [local instance] MvPolynomial.gradedAlgebra
variable {n : ℕ} [NeZero n]

theorem spec_ideal_principal {R : Type} [CommRing R] (I : (fieldBase R).IdealSheafData)
    (g : R) (hg : g ≠ 0) (h : specIdeal I = Ideal.span {g}) (t : fieldBase R)
    [AlgebraicGeometry.IsIntegral (fieldBase R)] :
    ∃ a : (fieldBase R).presheaf.stalk t, a ≠ 0 ∧ stalkIdeal I t = Ideal.span {a} := by
  let e := Scheme.ΓSpecIso (CommRingCat.of R)
  let U : (fieldBase R).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  have he : (I.ideal U).map e.hom.hom = Ideal.span {g} := h
  have hs := congrArg (Ideal.map e.inv.hom) he
  rw [Ideal.map_map,←CommRingCat.hom_comp,e.hom_inv_id,Ideal.map_span,Set.image_singleton] at hs
  change (I.ideal U).map (RingHom.id _) = _ at hs
  rw [Ideal.map_id] at hs
  let r := ((fieldBase R).presheaf.germ U.1 t trivial).hom
  have hr : Function.Injective r := germ_injective_of_isIntegral (fieldBase R) t trivial
  have hv : e.inv.hom g ≠ 0 := (map_ne_zero_iff _ (ConcreteCategory.bijective_of_isIso e.inv).1).mpr hg
  refine ⟨r (e.inv.hom g),(map_ne_zero_iff _ hr).mpr hv,?_⟩
  rw [stalk_ideal_open I U t trivial,hs,Ideal.map_span,Set.image_singleton]


theorem graph_principal_centers (n : ℕ) [NeZero n] [AlgebraicGeometry.IsIntegral (scheme n)] :
    principalCenters (graphTuple n).left := by
  intro t d
  obtain ⟨i,y,hy⟩ := (atlas n).cover t
  subst t
  change (principalPatch (chartDenominator i)) at y
  let : IsOpenImmersion (chartMap i) := chartMap_open i
  let : IsIso ((chartMap i).stalkMap y) := inferInstance
  let : IsDomain (ChartRing i) := Function.Injective.isDomain _ (chartEmbedding_injective i)
  have h := (graph_center_chart i d).trans (direction_ideal i d)
  obtain ⟨a,ha,he⟩ := spec_ideal_principal _ _ (direction_generator_ne i d) h y
  rw [stalk_ideal_pullback] at he
  let f := (chartMap i).stalkMap y
  let g := inv f
  have hs := congrArg (Ideal.map g.hom) he
  rw [Ideal.map_map,←CommRingCat.hom_comp,IsIso.hom_inv_id,Ideal.map_span,Set.image_singleton] at hs
  change (stalkIdeal _ _).map (RingHom.id _) = _ at hs
  rw [Ideal.map_id] at hs
  exact ⟨g.hom a,(map_ne_zero_iff _ (ConcreteCategory.bijective_of_isIso g).1).mpr ha,hs⟩


theorem finite_line_value {F : Type} [Field F] [CharZero F] (f : fieldBase F ⟶ lineSpace.left)
    (h : Set.range f ⊆ Set.range (Proj.awayι _ (X false) (pivot_mem _) Nat.zero_lt_one)) :
    ∃ a : F, f = projectiveValue (fun c : Bool => if c then a else 1) false one_ne_zero := by
  let g := Proj.awayι _ (X false) (pivot_mem _) Nat.zero_lt_one
  let l := IsOpenImmersion.lift g f h
  let ψ : DegreeZero false →+* F := (Spec.preimage l).hom
  let v := ψ ∘ chartCoordinate false
  have hv : v false = 1 := by simp [v,chart_coordinate_pivot]
  refine ⟨v true,?_⟩
  let z : Bool → F := fun c => if c then v true else 1
  have he : (z false)⁻¹ • z = v := by
    funext c
    cases c <;> simp [z,hv]
  change f = projectiveValue z false one_ne_zero
  unfold projectiveValue
  have hf : f = Spec.map (CommRingCat.ofHom ψ) ≫ g := by
    change f = Spec.map (Spec.preimage l) ≫ g
    rw [Spec.map_preimage]
    exact (IsOpenImmersion.lift_fac g f h).symm
  erw [hf,chart_eval_recover false ψ]
  congr 5
  exact congrArg (aeval (R := ℚ)) he.symm

theorem generic_tuple_from_map {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T]
    [CharZero T.functionField] (ρ : T ⟶ (tupleSpace n).left)
    (q : scheme n ⟶ T) (hq : q ≫ ρ = (graphTuple n).left) (hn : 2 ≤ n) :
    ∃ x : Fin n → T.functionField, genericTuple ρ x := by
  let p : Pivot n := ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp [Fin.ext_iff]⟩
  let i : SchemeChartIndex n := .inl p
  let a := (atlas n).generic i ≫ chartMap i
  let y := IsLocalRing.closedPoint (FunctionField n)
  let g := Proj.awayι _ (X false) (pivot_mem _) Nat.zero_lt_one
  have h (j : Fin n) : Set.range (genericMap T ≫ ρ ≫ (tupleCoord j).left) ⊆ Set.range g := by
    let f := ρ ≫ (tupleCoord j).left
    have he : a ≫ q ≫ f = projectiveValue (fun c : Bool => if c then genericX n j else 1)
        false one_ne_zero := by
      unfold f
      rw [←Category.assoc q,hq]
      exact generic_tuple_chart i j
    have hy : f (q (a y)) ∈ Set.range g := by
      change (a ≫ q ≫ f) y ∈ _
      rw [he]
      exact ⟨_,rfl⟩
    rintro _ ⟨z,rfl⟩
    change f (genericMap T z) ∈ Set.range g
    rw [Subsingleton.elim z (IsLocalRing.closedPoint T.functionField)]
    change f (T.fromSpecStalk (genericPoint T) _) ∈ _
    rw [Scheme.fromSpecStalk_closedPoint]
    exact (genericPoint_specializes (q (a y))).mem_open
      ((IsOpenImmersion.isOpen_range g).preimage f.continuous) hy
  choose x hx using fun j => finite_line_value _ (h j)
  exact ⟨x,hx⟩


theorem principal_model_iso {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T]
    [CharZero T.functionField] (ρ : T ⟶ (tupleSpace n).left) (hn : 2 ≤ n)
    (h : principalCenters ρ) (q : scheme n ⟶ T) (hq : q ≫ ρ = (graphTuple n).left)
    (hT : ∀ e : T ⟶ T, e ≫ ρ = ρ → e = 𝟙 _) :
    ∃ e : scheme n ≅ T, e.hom ≫ ρ = (graphTuple n).left ∧ e.inv ≫ (graphTuple n).left = ρ := by
  obtain ⟨x,hx⟩ := generic_tuple_from_map ρ q hq hn
  exact center_model_iso ρ x h hx q hq hT

end SelmerRank.HigherRecord
