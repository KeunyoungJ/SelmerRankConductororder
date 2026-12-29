import SelmerRank.HigherSpecIdeal

/-! The tuple space and its four centers as closed immersions over
the rational base. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {n : ℕ}

abbrev lineSpace := projectiveFactorSpace Bool

abbrev tupleCoord (i : Fin n) : tupleSpace n ⟶ lineSpace :=
  Limits.Pi.π (fun _ : Fin n => lineSpace) i

def tupleSucc (n : ℕ) : tupleSpace (n+1) ≅ lineSpace ⨯ tupleSpace n where
  hom := prod.lift (tupleCoord 0) (Limits.Pi.lift fun i => tupleCoord i.succ)
  inv := Limits.Pi.lift fun i => Fin.cases prod.fst (fun j => prod.snd ≫ tupleCoord j) i
  hom_inv_id := by
    apply Limits.Pi.hom_ext
    intro i
    rw [Category.assoc,Limits.Pi.lift_comp_π,Category.id_comp]
    cases i using Fin.cases
    · simp [tupleCoord]
    · simp [tupleCoord]
  inv_hom_id := by
    apply prod.hom_ext
    · simp [tupleCoord]
    · apply Limits.Pi.hom_ext
      intro i
      simp [tupleCoord]

theorem tuple_proper (n : ℕ) : IsProper (tupleSpace n).hom := by
  induction n with
  | zero =>
    let u : Over.mk (𝟙 rationalBase) ⟶ tupleSpace 0 := Limits.Pi.lift fun i => i.elim0
    have h : (tupleSpace 0).hom ≫ u.left = 𝟙 _ := by
      have he : Over.homMk (tupleSpace 0).hom rfl ≫ u = 𝟙 (tupleSpace 0) :=
        Limits.Pi.hom_ext _ _ fun i => i.elim0
      exact congrArg (fun g : tupleSpace 0 ⟶ tupleSpace 0 => g.left) he
    let : IsIso (tupleSpace 0).hom := ⟨u.left,h,u.w⟩
    infer_instance
  | succ n ih =>
    let : IsProper lineSpace.hom := projection_proper Bool
    let e := Over.prodLeftIsoPullback lineSpace (tupleSpace n)
    let a := (tupleSucc n).hom
    have he : (tupleSpace (n+1)).hom = a.left ≫ e.hom ≫ pullback.snd _ _ ≫ (tupleSpace n).hom := by
      rw [←Category.assoc e.hom,Over.prodLeftIsoPullback_hom_snd]
      exact (a ≫ prod.snd).w.symm
    rw [he]
    infer_instance


def tupleDiagonal (n : ℕ) : lineSpace ⟶ tupleSpace n :=
  Limits.Pi.lift fun _ => 𝟙 _

theorem tuple_diagonal_coord (i : Fin n) :
    (tupleDiagonal n).left ≫ (tupleCoord i).left = 𝟙 _ := by
  have h : tupleDiagonal n ≫ tupleCoord i = 𝟙 lineSpace :=
    Limits.Pi.lift_comp_π (fun _ : Fin n => 𝟙 lineSpace) i
  exact congrArg (fun f : lineSpace ⟶ lineSpace => f.left) h

theorem tuple_diagonal_closed [NeZero n] : IsClosedImmersion (tupleDiagonal n).left := by
  let : IsProper (tupleSpace n).hom := tuple_proper n
  let p := tupleCoord (0 : Fin n)
  let : IsSeparated p.left := by
    have : IsProper (p.left ≫ lineSpace.hom) := p.w.symm ▸ tuple_proper n
    exact IsSeparated.of_comp _ lineSpace.hom
  have : IsClosedImmersion ((tupleDiagonal n).left ≫ p.left) := by
    rw [tuple_diagonal_coord 0]
    infer_instance
  exact IsClosedImmersion.of_comp _ p.left

def lineSection (v : Bool → ℚ) (k : Bool) (hk : v k = 1) :
    Over.mk (𝟙 rationalBase) ⟶ lineSpace :=
  Over.homMk (normalizedProjective v k hk) (by
    apply Spec.preimage_injective
    exact CommRingCat.hom_ext (RingHom.ext_rat _ _))

def tupleMarked (n : ℕ) (v : Bool → ℚ) (k : Bool) (hk : v k = 1) :
    Over.mk (𝟙 rationalBase) ⟶ tupleSpace n := lineSection v k hk ≫ tupleDiagonal n

theorem tuple_marked_coord (v : Bool → ℚ) (k : Bool) (hk : v k = 1) (i : Fin n) :
    (tupleMarked n v k hk).left ≫ (tupleCoord i).left = normalizedProjective v k hk := by
  change (lineSection v k hk).left ≫ (tupleDiagonal n).left ≫ _ = _
  rw [tuple_diagonal_coord,Category.comp_id]
  rfl

theorem tuple_marked_closed (v : Bool → ℚ) (k : Bool) (hk : v k = 1) :
    IsClosedImmersion (tupleMarked n v k hk).left := by
  let : IsProper (tupleSpace n).hom := tuple_proper n
  have : IsClosedImmersion ((tupleMarked n v k hk).left ≫ (tupleSpace n).hom) := by
    rw [(tupleMarked n v k hk).w]
    change IsClosedImmersion (𝟙 rationalBase)
    infer_instance
  exact IsClosedImmersion.of_comp _ (tupleSpace n).hom

def tupleDiagonalIdeal (n : ℕ) := (tupleDiagonal n).left.ker

def tupleMarkedIdeal (n : ℕ) (v : Bool → ℚ) (k : Bool) (hk : v k = 1) :=
  (tupleMarked n v k hk).left.ker


variable {T : Scheme.{0}}

theorem tuple_diagonal_factor [NeZero n] (f : T ⟶ (tupleSpace n).left) :
    (∃ g : T ⟶ lineSpace.left, g ≫ (tupleDiagonal n).left = f) ↔
      ∀ i j : Fin n, f ≫ (tupleCoord i).left = f ≫ (tupleCoord j).left := by
  constructor
  · rintro ⟨g,rfl⟩ i j
    rw [Category.assoc,Category.assoc,tuple_diagonal_coord,tuple_diagonal_coord]
  · intro h
    refine ⟨f ≫ (tupleCoord 0).left,?_⟩
    apply tuple_projection_ext
    · rw [Category.assoc,(tupleDiagonal n).w,Category.assoc,(tupleCoord 0).w]
    · intro i
      rw [Category.assoc,tuple_diagonal_coord,Category.comp_id]
      exact h 0 i

theorem tuple_marked_factor (f : T ⟶ (tupleSpace n).left) (v : Bool → ℚ) (k : Bool) (hk : v k = 1) :
    (∃ g : T ⟶ rationalBase, g ≫ (tupleMarked n v k hk).left = f) ↔
      ∀ i : Fin n, f ≫ (tupleCoord i).left =
        (f ≫ (tupleSpace n).hom) ≫ normalizedProjective v k hk := by
  constructor
  · rintro ⟨g,rfl⟩ i
    rw [Category.assoc,Category.assoc g (tupleMarked n v k hk).left (tupleSpace n).hom,
      (tupleMarked n v k hk).w,tuple_marked_coord]
    rfl
  · intro h
    refine ⟨f ≫ (tupleSpace n).hom,?_⟩
    apply tuple_projection_ext
    · rw [Category.assoc,(tupleMarked n v k hk).w]
      exact Category.comp_id _
    · intro i
      rw [Category.assoc,tuple_marked_coord]
      exact (h i).symm


variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem tuple_diagonal_pullback [NeZero n] (f : fieldBase R ⟶ (tupleSpace n).left)
    (v : Fin n → Bool → R) (k : Fin n → Bool) (hv : ∀ i, v i (k i) = 1)
    (h : ∀ i, f ≫ (tupleCoord i).left = normalizedProjective (v i) (k i) (hv i)) :
    specIdeal ((tupleDiagonalIdeal n).comap f) = Ideal.span
      (Set.range fun ij : Fin n × Fin n =>
        v ij.1 true * v ij.2 false - v ij.1 false * v ij.2 true) := by
  let : IsClosedImmersion (tupleDiagonal n).left := tuple_diagonal_closed
  apply eq_of_forall_ge_iff
  intro J
  rw [tupleDiagonalIdeal,spec_ideal_factor,tuple_diagonal_factor,Ideal.span_le,Set.range_subset_iff]
  constructor
  · intro he ij
    have e := he ij.1 ij.2
    rw [Category.assoc,Category.assoc,h,h] at e
    exact (normalized_line_quotient J _ _ _ _ (hv _) (hv _)).mp e
  · intro he i j
    rw [Category.assoc,Category.assoc,h,h]
    exact (normalized_line_quotient J _ _ _ _ (hv _) (hv _)).mpr (he (i,j))


theorem tuple_marked_pullback (f : fieldBase R ⟶ (tupleSpace n).left)
    (v : Fin n → Bool → R) (k : Fin n → Bool) (hv : ∀ i, v i (k i) = 1)
    (h : ∀ i, f ≫ (tupleCoord i).left = normalizedProjective (v i) (k i) (hv i))
    (w : Bool → ℚ) (l : Bool) (hw : w l = 1) :
    specIdeal ((tupleMarkedIdeal n w l hw).comap f) = Ideal.span
      (Set.range fun i : Fin n =>
        v i true * algebraMap ℚ R (w false) - v i false * algebraMap ℚ R (w true)) := by
  let : IsClosedImmersion (tupleMarked n w l hw).left := tuple_marked_closed w l hw
  have he : f ≫ (tupleSpace n).hom = Spec.map (CommRingCat.ofHom (algebraMap ℚ R)) := by
    apply Spec.preimage_injective
    exact CommRingCat.hom_ext (RingHom.ext_rat _ _)
  apply eq_of_forall_ge_iff
  intro J
  rw [tupleMarkedIdeal,spec_ideal_factor,Ideal.span_le,Set.range_subset_iff]
  erw [tuple_marked_factor _ w l hw]
  have hc (i : Fin n) : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ f) ≫
      (tupleCoord i).left = ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ f) ≫
        (tupleSpace n).hom) ≫ normalizedProjective w l hw ↔
      v i true * algebraMap ℚ R (w false) - v i false * algebraMap ℚ R (w true) ∈ J := by
    rw [Category.assoc,Category.assoc (Spec.map _) f (tupleSpace n).hom,h,he,
      Category.assoc (Spec.map _) (Spec.map _),normalized_projective_map]
    exact normalized_line_quotient J _ _ _ _ (hv i) (by simp [hw])
  exact forall_congr' hc


def tupleCenter (n : ℕ) : DirectionFactor → (tupleSpace n).left.IdealSheafData
  | .zero => tupleMarkedIdeal n (fun c => if c then 0 else 1) false rfl
  | .pole => tupleMarkedIdeal n (fun c => if c then 1 else 0) true rfl
  | .one => tupleMarkedIdeal n (fun _ => 1) false rfl
  | .diagonal => tupleDiagonalIdeal n

def tupleEntry (v : Fin n → Bool → R) : (d : DirectionFactor) → Coord n (.inr d) → R
  | .zero => fun j => v j.1 true
  | .pole => fun j => v j.1 false
  | .one => fun j => v j.1 true - v j.1 false
  | .diagonal => fun j => v j.1.1 true * v j.1.2 false - v j.1.1 false * v j.1.2 true

omit [Algebra ℚ R] in
theorem tuple_entry_span (v : Fin n → Bool → R) (k : Fin n → Bool) (hv : ∀ i, v i (k i) = 1)
    (d : DirectionFactor) :
    Ideal.span (Set.range (selectDirection (rawDirections (fun i => v i true) (fun i => v i false)) d)) =
      Ideal.span (Set.range (tupleEntry v d)) := by
  apply le_antisymm
  · rw [Ideal.span_le,Set.range_subset_iff]
    intro j
    cases d <;> simp only [selectDirection,factorValue,rawDirections,tupleEntry]
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self j))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self j))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self j))
    · rw [mul_comm (v j.1.2 true)]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self j))
  · rw [Ideal.span_le,Set.range_subset_iff]
    intro j
    apply Ideal.subset_span
    have he (i : Fin n) : (if k i then v i true else v i false) = 1 := by
      cases hk : k i <;> simpa [hk] using hv i
    cases d <;> refine ⟨(j.1,k),?_⟩ <;>
      simp [selectDirection,factorValue,rawDirections,tupleEntry,padding,he]
    rw [mul_comm (v j.1.2 true)]


theorem tuple_center_pullback [NeZero n] (f : fieldBase R ⟶ (tupleSpace n).left)
    (v : Fin n → Bool → R) (k : Fin n → Bool) (hv : ∀ i, v i (k i) = 1)
    (h : ∀ i, f ≫ (tupleCoord i).left = normalizedProjective (v i) (k i) (hv i))
    (d : DirectionFactor) :
    specIdeal ((tupleCenter n d).comap f) = Ideal.span
      (Set.range (selectDirection (rawDirections (fun i => v i true) (fun i => v i false)) d)) := by
  rw [tuple_entry_span v k hv]
  cases d
  · rw [tupleCenter,tuple_marked_pullback f v k hv h]
    simp only [Bool.false_eq_true,↓reduceIte,map_zero,map_one,mul_zero,mul_one,sub_zero]
    congr 1
    ext x
    exact ⟨fun ⟨i,hi⟩ => ⟨(i,k),hi⟩,fun ⟨j,hj⟩ => ⟨j.1,hj⟩⟩
  · rw [tupleCenter,tuple_marked_pullback f v k hv h]
    simp only [Bool.false_eq_true,↓reduceIte,map_zero,map_one,mul_zero,mul_one,zero_sub]
    apply le_antisymm
    · rw [Ideal.span_le,Set.range_subset_iff]
      intro i
      exact neg_mem (Ideal.subset_span ⟨(i,k),rfl⟩)
    · rw [Ideal.span_le,Set.range_subset_iff]
      intro j
      change v j.1 false ∈ _
      rw [←neg_neg (v j.1 false)]
      exact neg_mem (Ideal.subset_span ⟨j.1,rfl⟩)
  · rw [tupleCenter,tuple_marked_pullback f v k hv h]
    simp only [map_one,mul_one]
    congr 1
    ext x
    exact ⟨fun ⟨i,hi⟩ => ⟨(i,k),hi⟩,fun ⟨j,hj⟩ => ⟨j.1,hj⟩⟩
  · rw [tupleCenter,tuple_diagonal_pullback f v k hv h]
    congr 1
    ext x
    exact ⟨fun ⟨ij,hi⟩ => ⟨(ij,k),hi⟩,fun ⟨j,hj⟩ => ⟨j.1,hj⟩⟩

end SelmerRank.HigherRecord
