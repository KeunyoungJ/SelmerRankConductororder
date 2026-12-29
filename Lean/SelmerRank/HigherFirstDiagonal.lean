import SelmerRank.HigherFirstUniversal

/-! The inverse inclusion for the lifted diagonal ideal uses the stalk of
the diagonal and the common pivot of the marked coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {n : ℕ} {B : Scheme.{0}} {R : Type} [CommRing R]

theorem first_line_injective [Algebra ℚ R] (b : Bool) {x y : R}
    (h : firstLine b x = firstLine b y) : x = y := by
  have he := normalized_projective_injective _ _ _ (first_value_pivot b x)
    (first_value_pivot b y) h
  have e := congrFun he (!b)
  cases b <;> simpa [firstValue] using e

theorem first_diagonal_coordinates {π : B ⟶ (tupleSpace n).left}
    (δ : lineSpace.left ⟶ B) (hδ : δ ≫ π = (tupleDiagonal n).left) (z : lineSpace.left)
    [Algebra ℚ (B.presheaf.stalk (δ z))] [Algebra ℚ (lineSpace.left.presheaf.stalk z)]
    (b : Bool) (x : Fin n → B.presheaf.stalk (δ z))
    (h : ∀ i, (B.fromSpecStalk (δ z) ≫ π) ≫ (tupleCoord i).left = firstLine b (x i)) :
    ∀ i, firstLine b ((δ.stalkMap z).hom (x i)) = lineSpace.left.fromSpecStalk z := by
  intro i
  rw [←first_line_map,←h,←Category.assoc,←Category.assoc]
  change (Spec.map (δ.stalkMap z) ≫ B.fromSpecStalk (δ z)) ≫ _ ≫ _ = _
  rw [Scheme.SpecMap_stalkMap_fromSpecStalk,Category.assoc,←Category.assoc δ π,hδ,
    tuple_diagonal_coord,Category.comp_id]


theorem first_diagonal_sub {S : Type} [CommRing S] [IsDomain S]
    (φ : R →+* S) (x w u : Fin n → R) (i : Fin n) (h : firstIncidence i x w u)
    (hn : φ (x i) * (φ (x i) - 1) ≠ 0) (he : ∀ j, φ (x j) = φ (x i)) :
    coordinateIdeal (fun a => u a - w a) ≤ RingHom.ker φ := by
  rw [coordinateIdeal,Ideal.span_le,Set.range_subset_iff]
  intro a
  change φ (u a - w a) = 0
  apply (mul_eq_zero.mp (show (φ (x i) * (φ (x i) - 1)) * φ (u a - w a) = 0 from ?_)).resolve_left hn
  rw [←map_one φ,←map_sub,←map_mul,←map_mul]
  have e : x i * (x i - 1) * (u a - w a) = x a - x i := by
    linear_combination (x i - 1) * (h.2.2 a).1 - x i * (h.2.2 a).2
  rw [e,map_sub,he,sub_self]


theorem first_diagonal_ker {π : B ⟶ (tupleSpace n).left}
    (δ : lineSpace.left ⟶ B) [IsClosedImmersion δ] (hδ : δ ≫ π = (tupleDiagonal n).left)
    (z : lineSpace.left) [Algebra ℚ (B.presheaf.stalk (δ z))]
    [Algebra ℚ (lineSpace.left.presheaf.stalk z)] [IsDomain (lineSpace.left.presheaf.stalk z)]
    (b : Bool) (x w u : Fin n → B.presheaf.stalk (δ z)) (i : Fin n)
    (h : firstIncidence i x w u) (hn : x i * (x i - 1) ≠ 0)
    (hf : ∀ a, (B.fromSpecStalk (δ z) ≫ π) ≫ (tupleCoord a).left = firstLine b (x a)) :
    coordinateIdeal (fun a => u a - w a) ≤ stalkIdeal δ.ker (δ z) := by
  rw [stalk_ker_eq]
  apply first_diagonal_sub _ x w u i h
  · let ψ := (δ.stalkMap z).hom
    let r := π ≫ (tupleCoord i).left
    have hr : B.fromSpecStalk (δ z) ≫ r = firstLine b (x i) := by
      rw [←Category.assoc]
      exact hf i
    have hz : (B.fromSpecStalk (δ z) ≫ r) (IsLocalRing.closedPoint _) = z := by
      change r (B.fromSpecStalk (δ z) (IsLocalRing.closedPoint _)) = z
      rw [Scheme.fromSpecStalk_closedPoint]
      change (δ ≫ π ≫ (tupleCoord i).left) z = z
      rw [←Category.assoc,hδ,tuple_diagonal_coord]
      rfl
    let A := B.presheaf.stalk (δ z)
    let g : Spec A ⟶ lineSpace.left := B.fromSpecStalk (δ z) ≫ r
    have hz' : g (IsLocalRing.closedPoint A) = z := hz
    have hd : ∃ d : lineSpace.left.presheaf.stalk z ⟶ A,
        Spec.map d ≫ lineSpace.left.fromSpecStalk z = g := by
      rw [←hz']
      exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk g⟩
    obtain ⟨d,hd⟩ := hd
    have hq : d.hom (ψ (x i)) = x i := by
      apply first_line_injective b
      refine (first_line_map d.hom b (ψ (x i))).symm.trans ?_
      exact (congrArg (fun a => Spec.map d ≫ a) (first_diagonal_coordinates δ hδ z b x hf i)).trans
        (hd.trans hr)
    intro e
    apply hn
    have he := congrArg d.hom e
    rw [map_mul,map_sub,map_one,map_zero,hq] at he
    exact he
  · intro j
    exact first_line_injective b ((first_diagonal_coordinates δ hδ z b x hf j).trans
      (first_diagonal_coordinates δ hδ z b x hf i).symm)


def firstCenters (n : ℕ) : (tupleSpace n).left.IdealSheafData :=
  tupleCenter n .zero * tupleCenter n .pole * tupleCenter n .one

theorem first_stalk_markers {π : B ⟶ (tupleSpace n).left} (p : B) (b : Bool) :
    let I := fun d => stalkIdeal ((tupleCenter n d).comap π) p
    stalkIdeal ((firstCenters n).comap π) p = I (firstMark b) * I .one * I (firstOther b) := by
  intro I
  rw [firstCenters,ideal_comap_mul,ideal_comap_mul,
    stalk_ideal_mul,stalk_ideal_mul]
  cases b <;> simp only [I,firstMark,firstOther,Bool.false_eq_true,↓reduceIte] <;> ac_rfl

theorem first_stalk_product [NeZero n] [AlgebraicGeometry.IsIntegral B]
    [AlgebraicGeometry.IsIntegral lineSpace.left] {π : B ⟶ (tupleSpace n).left}
    (hπ : FirstUniversal π) (δ : lineSpace.left ⟶ B) [IsClosedImmersion δ]
    (hδ : δ ≫ π = (tupleDiagonal n).left) (p : B)
    (hd : stalkIdeal ((tupleCenter n .diagonal).comap π) p ≠ ⊤) :
    stalkIdeal ((tupleCenter n .diagonal).comap π) p =
      stalkIdeal ((firstCenters n).comap π) p * stalkIdeal δ.ker p := by
  let R : Type := B.presheaf.stalk p
  let f : fieldBase R ⟶ B := B.fromSpecStalk p
  let : Algebra ℚ R := (Spec.preimage (f ≫ π ≫ (tupleSpace n).hom)).hom.toAlgebra
  let I := fun d => stalkIdeal ((tupleCenter n d).comap π) p
  have hi (d : DirectionFactor) : I d = specIdeal ((tupleCenter n d).comap (f ≫ π)) :=
    congrArg specIdeal (Scheme.IdealSheafData.comap_comp (tupleCenter n d) f π).symm
  obtain ⟨b,x,hx⟩ := first_common_chart (f ≫ π) (by rw [←hi]; exact hd)
  obtain ⟨h0,h1,h2,h3⟩ := first_affine_ideals _ b x hx
  dsimp only at h0 h1 h2 h3
  have hp (d : DirectionFactor) (he : d ≠ .diagonal) :
      ∃ g : R, g ≠ 0 ∧ specIdeal ((tupleCenter n d).comap (f ≫ π)) = Ideal.span {g} := by
    rw [←hi]
    exact hπ.principal p d he
  obtain ⟨i,w,u,hn,he⟩ := first_incidence_of_principal x
    (h0 ▸ hp (firstMark b) (by cases b <;> simp [firstMark]))
    (h1 ▸ hp .one (by simp)) (by rw [←h3,←hi]; exact hd)
  rw [first_stalk_markers p b]
  change I .diagonal = I (firstMark b) * I .one * I (firstOther b) * _
  rw [hi,hi,hi,hi]
  rw [h0,h1,h2,h3,←Ideal.one_eq_top,mul_one,first_ideal_product x w u i he]
  congr 1
  apply le_antisymm
  · by_cases e : p ∈ Set.range δ
    · obtain ⟨z,rfl⟩ := e
      let : Algebra ℚ (lineSpace.left.presheaf.stalk z) :=
        (Spec.preimage (lineSpace.left.fromSpecStalk z ≫ lineSpace.hom)).hom.toAlgebra
      exact first_diagonal_ker δ hδ z b x w u i he hn hx
    · rw [stalk_ker_off δ p e]
      exact le_top
  · exact first_chart_specialization hπ δ hδ f b x w u i he hn hx


theorem first_stalk_le {T : Scheme.{0}} (I J : T.IdealSheafData) (h : I ≤ J) (t : T) :
    stalkIdeal I t ≤ stalkIdeal J t := by
  apply Ideal.map_mono
  exact Scheme.IdealSheafData.equivOfIsAffine.toOrderIso.monotone
    (Scheme.IdealSheafData.comap_mono _ h)

theorem first_marked_le [NeZero n] (d : DirectionFactor) :
    tupleCenter n .diagonal ≤ tupleCenter n d := by
  have h (v : Bool → ℚ) (k : Bool) (hk : v k = 1) :
      tupleDiagonalIdeal n ≤ tupleMarkedIdeal n v k hk := by
    rw [tupleDiagonalIdeal,tupleMarkedIdeal,tupleMarked,Over.comp_left]
    exact (lineSection v k hk).left.le_ker_comp (tupleDiagonal n).left
  cases d
  · exact h _ _ _
  · exact h _ _ _
  · exact h _ _ _
  · exact le_rfl

theorem first_global_product [NeZero n] [AlgebraicGeometry.IsIntegral B]
    [AlgebraicGeometry.IsIntegral lineSpace.left] {π : B ⟶ (tupleSpace n).left}
    (hπ : FirstUniversal π) (δ : lineSpace.left ⟶ B) [IsClosedImmersion δ]
    (hδ : δ ≫ π = (tupleDiagonal n).left) :
    (tupleCenter n .diagonal).comap π = (firstCenters n).comap π * δ.ker := by
  apply stalk_ideal_ext
  intro p
  rw [stalk_ideal_mul]
  by_cases hd : stalkIdeal ((tupleCenter n .diagonal).comap π) p = ⊤
  · have hm (d : DirectionFactor) : stalkIdeal ((tupleCenter n d).comap π) p = ⊤ := by
      apply top_unique
      rw [←hd]
      exact first_stalk_le _ _ (Scheme.IdealSheafData.comap_mono π (first_marked_le d)) p
    have hk : stalkIdeal δ.ker p = ⊤ := by
      apply top_unique
      rw [←hd]
      apply first_stalk_le
      rw [tupleCenter,tupleDiagonalIdeal,←hδ,Scheme.Hom.ker_comp]
      exact Scheme.IdealSheafData.comap_map_le _ _
    rw [first_stalk_markers p false,hd,hk]
    simp only [hm,←Ideal.one_eq_top,mul_one]
  exact first_stalk_product hπ δ hδ p hd

end SelmerRank.HigherRecord
