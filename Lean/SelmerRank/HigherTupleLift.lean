import SelmerRank.HigherTupleCenter

/-! Lifting a tuple from an integral scheme whose four center ideals
are locally principal and nonzero, with its generic tuple fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T] {n : ℕ} [NeZero n]

def principalCenters (ρ : T ⟶ (tupleSpace n).left) : Prop :=
  ∀ (t : T) (d : DirectionFactor), ∃ g : T.presheaf.stalk t, g ≠ 0 ∧
    stalkIdeal ((tupleCenter n d).comap ρ) t = Ideal.span {g}

def genericTuple (ρ : T ⟶ (tupleSpace n).left) [CharZero T.functionField]
    (x : Fin n → T.functionField) : Prop :=
  ∀ i : Fin n, genericMap T ≫ ρ ≫ (tupleCoord i).left =
    projectiveValue (fun c : Bool => if c then x i else 1) false one_ne_zero

omit [NeZero n] in
theorem tuple_stalk_coordinates [CharZero T.functionField]
    (ρ : T ⟶ (tupleSpace n).left) (x : Fin n → T.functionField) (hx : genericTuple ρ x)
    (t : T) :
    let _ : Algebra ℚ (T.presheaf.stalk t) :=
      (Spec.preimage (T.fromSpecStalk t ≫ ρ ≫ (tupleSpace n).hom)).hom.toAlgebra
    let φ := algebraMap (T.presheaf.stalk t) T.functionField
    ∃ (v : Fin n → Bool → T.presheaf.stalk t) (k : Fin n → Bool)
      (hv : ∀ i, v i (k i) = 1),
      (∀ i, (T.fromSpecStalk t ≫ ρ) ≫ (tupleCoord i).left =
        normalizedProjective (v i) (k i) (hv i)) ∧
      (∀ i, φ (v i false) ≠ 0) ∧ x = fun i => φ (v i true) / φ (v i false) := by
  intro A φ
  let : Algebra ℚ (T.presheaf.stalk t) := A
  choose v k hv he using fun i => @normalized_projective_exists Bool (T.presheaf.stalk t) _ A _
    ((T.fromSpecStalk t ≫ ρ) ≫ (tupleCoord i).left)
  have hh (i : Fin n) : ∀ b, (if b then x i else 1) * φ (v i false) = φ (v i b) := by
    have e : projectiveValue (fun c : Bool => if c then x i else 1) false one_ne_zero =
        Spec.map (CommRingCat.ofHom φ) ≫ normalizedProjective (v i) (k i) (hv i) := by
      rw [←he]
      erw [Category.assoc (T.fromSpecStalk t) ρ,←Category.assoc,show Spec.map (CommRingCat.ofHom φ) = stalkGeneric t from rfl,stalk_generic_base]
      exact (hx i).symm
    rw [normalized_projective_map] at e
    let z := fun c : Bool => if c then x i else 1
    have hz : (z false)⁻¹ • z = z := by
      simp [z]
    have h' : projectiveValue z false one_ne_zero = normalizedProjective z false rfl := by
      unfold projectiveValue normalizedProjective
      congr 3
      simp [hz]
    rw [h'] at e
    exact normalized_projective_ratio _ _ _ _ _ _ e
  have hb (i : Fin n) : φ (v i false) ≠ 0 := by
    intro h
    have e := hh i (k i)
    rw [hv,map_one,h,mul_zero] at e
    exact zero_ne_one e
  refine ⟨v,k,hv,he,hb,?_⟩
  funext i
  exact (eq_div_iff (hb i)).mpr (hh i true)


theorem local_principal_of_centers [CharZero T.functionField] (ρ : T ⟶ (tupleSpace n).left)
    (x : Fin n → T.functionField) (h : principalCenters ρ) (hx : genericTuple ρ x) (t : T) :
    LocalPrincipalTuple x t := by
  let : Algebra ℚ (T.presheaf.stalk t) :=
    (Spec.preimage (T.fromSpecStalk t ≫ ρ ≫ (tupleSpace n).hom)).hom.toAlgebra
  obtain ⟨v,k,hv,he,hb,hr⟩ := tuple_stalk_coordinates ρ x hx t
  refine ⟨fun i => v i true,fun i => v i false,hb,fun i => ?_,fun d => ?_,hr⟩
  · have e := hv i
    cases hk : k i
    · right
      rw [hk] at e
      exact ⟨1,e.symm⟩
    · left
      rw [hk] at e
      exact ⟨1,e.symm⟩
  · obtain ⟨g,hg,hp⟩ := h t d
    rw [stalkIdeal,←Scheme.IdealSheafData.comap_comp] at hp
    exact ⟨g,hg,(tuple_center_pullback _ v k hv he d).symm.trans hp⟩

theorem principal_center_lift [CharZero T.functionField] (ρ : T ⟶ (tupleSpace n).left)
    (x : Fin n → T.functionField) (h : principalCenters ρ) (hx : genericTuple ρ x) :
    ∃ (j : Index n) (hj : affine x j ≠ 0),
      ∃! f : T ⟶ scheme n, f ≫ (graphTuple n).left = ρ ∧
        genericMap T ≫ f ≫ embedding n = projectiveValue (affine x) j hj := by
  have hc := local_principal_of_centers ρ x h hx
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  let φ := algebraMap (T.presheaf.stalk t) T.functionField
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  let : Algebra ℚ (T.presheaf.stalk t) :=
    (Spec.preimage (T.fromSpecStalk t ≫ ρ ≫ (tupleSpace n).hom)).hom.toAlgebra
  obtain ⟨a,b,hb,hu,hp,he⟩ := hc t
  have hn : affine x ≠ 0 := by
    rw [he]
    exact (principal_graph_lift φ hφ a b hb hu hp).1
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  exact ⟨j,hj,principal_tuple_lift ρ x hc j hj hx⟩

end SelmerRank.HigherRecord
