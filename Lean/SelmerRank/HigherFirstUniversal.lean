import SelmerRank.HigherFirstAffine

/-! First blowup charts with three marked ideals. The universal property
is expressed on integral sources, using local generators at each stalk. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {n : ℕ} {B : Scheme.{0}} {R : Type} [CommRing R]

def firstAdmissible {T : Scheme.{0}} (f : T ⟶ (tupleSpace n).left) : Prop :=
  ∀ (t : T) (d : DirectionFactor), d ≠ .diagonal →
    ∃ g : T.presheaf.stalk t, g ≠ 0 ∧
      stalkIdeal ((tupleCenter n d).comap f) t = Ideal.span {g}

structure FirstUniversal (π : B ⟶ (tupleSpace n).left) : Prop where
  principal : firstAdmissible π
  lift : ∀ {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T] (f : T ⟶ (tupleSpace n).left),
    firstAdmissible f → ∃ g : T ⟶ B, g ≫ π = f
  unique : ∀ {T : Scheme.{0}} [AlgebraicGeometry.IsIntegral T] (f g : T ⟶ B),
    firstAdmissible (f ≫ π) → f ≫ π = g ≫ π → f = g

theorem first_spec_admissible [AlgebraicGeometry.IsIntegral (fieldBase R)]
    (f : fieldBase R ⟶ (tupleSpace n).left)
    (h : ∀ d, d ≠ .diagonal → ∃ g : R, g ≠ 0 ∧
      specIdeal ((tupleCenter n d).comap f) = Ideal.span {g}) : firstAdmissible f := by
  intro t d hd
  obtain ⟨g,hg,he⟩ := h d hd
  exact spec_ideal_principal _ g hg he t

theorem first_tuple_exists [Algebra ℚ R] (b : Bool) (x : Fin n → R) :
    ∃ f : fieldBase R ⟶ (tupleSpace n).left, ∀ i, f ≫ (tupleCoord i).left = firstLine b (x i) := by
  let a := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ R)))
  let u (i : Fin n) : a ⟶ lineSpace := Over.homMk (firstLine b (x i)) (by
    apply Spec.preimage_injective
    exact CommRingCat.hom_ext (RingHom.ext_rat _ _))
  refine ⟨(Limits.Pi.lift u).left,fun i => ?_⟩
  exact congrArg (fun g : a ⟶ lineSpace => g.left) (Limits.Pi.lift_comp_π u i)


theorem first_affine_admissible [NeZero n] [Algebra ℚ R] [AlgebraicGeometry.IsIntegral (fieldBase R)]
    (b : Bool) (x : Fin n → R) (g : R) (h0 : coordinateIdeal x = Ideal.span {g})
    (h1 : coordinateIdeal (fun a => x a - 1) = Ideal.span {g - 1})
    (hg : g ≠ 0) (hx : g - 1 ≠ 0) (f : fieldBase R ⟶ (tupleSpace n).left)
    (h : ∀ a, f ≫ (tupleCoord a).left = firstLine b (x a)) : firstAdmissible f := by
  obtain ⟨ha,hb,hc,_⟩ := first_affine_ideals f b _ h
  apply first_spec_admissible
  intro d hd
  have hA : ∃ g, g ≠ 0 ∧ specIdeal ((tupleCenter n (firstMark b)).comap f) = Ideal.span {g} :=
    ⟨_,hg,ha.trans h0⟩
  have hC : ∃ g, g ≠ 0 ∧ specIdeal ((tupleCenter n (firstOther b)).comap f) = Ideal.span {g} :=
    ⟨1,by intro e; exact hg (by rw [←mul_one g,e,mul_zero]),hc.trans (by simp)⟩
  cases d
  · cases b
    · exact hA
    · exact hC
  · cases b
    · exact hC
    · exact hA
  · exact ⟨_,hx,hb.trans h1⟩
  · exact False.elim (hd rfl)

theorem first_chart_admissible [NeZero n] (b : Bool) (i : Fin n)
    (f : fieldBase (MvPolynomial (Fin n) ℚ) ⟶ (tupleSpace n).left)
    (h : ∀ a, f ≫ (tupleCoord a).left = firstLine b (universalFirst i a)) :
    firstAdmissible f := by
  obtain ⟨h0,h1,_⟩ := universal_first_ideals i
  apply first_affine_admissible b _ _ h0 h1 (X_ne_zero i) _ f h
  intro he
  have e := congrArg (eval (fun _ => 0)) he
  simp at e

theorem first_chart_lift [NeZero n] {π : B ⟶ (tupleSpace n).left} (hπ : FirstUniversal π)
    (b : Bool) (i : Fin n) :
    ∃ β : fieldBase (MvPolynomial (Fin n) ℚ) ⟶ B,
      ∀ a, (β ≫ π) ≫ (tupleCoord a).left = firstLine b (universalFirst i a) := by
  obtain ⟨f,hf⟩ := first_tuple_exists b (universalFirst i)
  obtain ⟨β,hβ⟩ := hπ.lift f (first_chart_admissible b i f hf)
  exact ⟨β,by rw [hβ]; exact hf⟩


theorem first_tuple_ext {T : Scheme.{0}} (s t : T ⟶ (tupleSpace n).left)
    (h : ∀ i, s ≫ (tupleCoord i).left = t ≫ (tupleCoord i).left) [NeZero n] : s = t := by
  apply tuple_projection_ext
  · have w := (tupleCoord (0 : Fin n)).w
    rw [←w,←Category.assoc,h,Category.assoc]
  · exact h

theorem first_chart_diagonal [NeZero n] {π : B ⟶ (tupleSpace n).left} (hπ : FirstUniversal π)
    (δ : lineSpace.left ⟶ B) (hδ : δ ≫ π = (tupleDiagonal n).left)
    (b : Bool) (i : Fin n) (β : fieldBase (MvPolynomial (Fin n) ℚ) ⟶ B)
    (hβ : ∀ a, (β ≫ π) ≫ (tupleCoord a).left = firstLine b (universalFirst i a)) :
    Spec.map (CommRingCat.ofHom (firstProjection ℚ i)) ≫ β = firstLine b (X i) ≫ δ := by
  apply hπ.unique
  · apply first_affine_admissible b (fun _ => X i) (X i) (coordinate_principal _ i (fun _ => dvd_refl _))
      (coordinate_principal _ i (fun _ => dvd_refl _)) (X_ne_zero i)
    · intro he
      have e := congrArg (eval (fun _ => 0)) he
      simp at e
    · intro a
      rw [Category.assoc,Category.assoc,←Category.assoc β π,hβ,first_line_map,universal_first_projection]
  apply first_tuple_ext
  intro a
  rw [Category.assoc (firstLine b (X i)) δ π,hδ,Category.assoc (firstLine b (X i)),
    tuple_diagonal_coord,Category.comp_id,Category.assoc (Spec.map _) β π,
    Category.assoc (Spec.map _) (β ≫ π),hβ,first_line_map,
    universal_first_projection]

theorem first_chart_ker [NeZero n] {π : B ⟶ (tupleSpace n).left} (hπ : FirstUniversal π)
    (δ : lineSpace.left ⟶ B) (hδ : δ ≫ π = (tupleDiagonal n).left)
    (b : Bool) (i : Fin n) (β : fieldBase (MvPolynomial (Fin n) ℚ) ⟶ B)
    (hβ : ∀ a, (β ≫ π) ≫ (tupleCoord a).left = firstLine b (universalFirst i a)) :
    specIdeal (δ.ker.comap β) ≤ firstIdeal ℚ i := by
  have h : specIdeal (δ.ker.comap β) ≤ RingHom.ker (firstProjection ℚ i) := by
    rw [spec_ideal_pullback_le,first_chart_diagonal hπ δ hδ b i β hβ]
    exact (firstLine b (X i)).le_ker_comp δ
  intro a ha
  have e := DFunLike.congr_fun (first_projection ℚ i).2 a
  change Ideal.Quotient.mk _ (firstProjection ℚ i a) = _ at e
  rw [show firstProjection ℚ i a = 0 from h ha,map_zero] at e
  exact Ideal.Quotient.eq_zero_iff_mem.mp e.symm


theorem first_chart_specialization [NeZero n] [Algebra ℚ R]
    [AlgebraicGeometry.IsIntegral (fieldBase R)] {π : B ⟶ (tupleSpace n).left}
    (hπ : FirstUniversal π) (δ : lineSpace.left ⟶ B) (hδ : δ ≫ π = (tupleDiagonal n).left)
    (f : fieldBase R ⟶ B) (b : Bool) (x w u : Fin n → R) (i : Fin n)
    (h : firstIncidence i x w u) (hn : x i * (x i - 1) ≠ 0)
    (hf : ∀ a, (f ≫ π) ≫ (tupleCoord a).left = firstLine b (x a)) :
    specIdeal (δ.ker.comap f) ≤ coordinateIdeal (fun a => u a - w a) := by
  obtain ⟨β,hβ⟩ := first_chart_lift hπ b i
  obtain ⟨φ,hφ,he⟩ := universal_first_specialize x w u i h
  have e : f = Spec.map (CommRingCat.ofHom φ) ≫ β := by
    apply hπ.unique
    · exact first_affine_admissible b x (x i)
        (coordinate_principal _ i (fun a => ⟨_,(h.2.2 a).1⟩))
        (coordinate_principal _ i (fun a => ⟨_,(h.2.2 a).2⟩))
        (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn) _ hf
    apply first_tuple_ext
    intro a
    rw [hf,Category.assoc,Category.assoc,←Category.assoc β π,hβ,first_line_map,hφ]
  rw [e,Scheme.IdealSheafData.comap_comp,spec_ideal_comap,←he]
  exact Ideal.map_mono (first_chart_ker hπ δ hδ b i β hβ)

end SelmerRank.HigherRecord
