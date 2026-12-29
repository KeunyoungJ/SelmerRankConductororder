import SelmerRank.HigherStalkKer

/-! The two affine charts of the first center cover the entire diagonal
over a local ring. The choice of chart is common to all coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {n : ℕ} {R : Type} [CommRing R]

def firstValue (b : Bool) (x : R) (c : Bool) := if c = b then 1 else x

theorem first_value_pivot (b : Bool) (x : R) : firstValue b x b = 1 := by simp [firstValue]

def firstLine (b : Bool) (x : R) [Algebra ℚ R] : fieldBase R ⟶ lineSpace.left :=
  normalizedProjective (firstValue b x) b (first_value_pivot b x)

def firstMark (b : Bool) : DirectionFactor := if b then .pole else .zero
def firstOther (b : Bool) : DirectionFactor := if b then .zero else .pole

theorem first_line_map [Algebra ℚ R] {S : Type} [CommRing S] [Algebra ℚ S] (φ : R →+* S)
    (b : Bool) (x : R) :
    Spec.map (CommRingCat.ofHom φ) ≫ firstLine b x = firstLine b (φ x) := by
  change Spec.map (CommRingCat.ofHom φ) ≫ normalizedProjective (firstValue b x) b _ =
    normalizedProjective (firstValue b (φ x)) b _
  rw [normalized_projective_map]
  have h : φ ∘ firstValue b x = firstValue b (φ x) := by
    funext c
    by_cases hc : c = b <;> simp [firstValue,hc]
  apply normalized_projective_congr
  intro i
  rw [first_value_pivot,mul_one,h]

theorem first_span_neg {ι : Type} (x : ι → R) :
    Ideal.span (Set.range (fun i => -x i)) = Ideal.span (Set.range x) := by
  apply le_antisymm <;> rw [Ideal.span_le,Set.range_subset_iff] <;> intro i
  · exact neg_mem (Ideal.subset_span (Set.mem_range_self i))
  · exact neg_neg (x i) ▸ neg_mem (Ideal.subset_span (Set.mem_range_self i))


theorem first_affine_ideals [NeZero n] [Algebra ℚ R] (f : fieldBase R ⟶ (tupleSpace n).left)
    (b : Bool) (x : Fin n → R) (h : ∀ i, f ≫ (tupleCoord i).left = firstLine b (x i)) :
    let I := fun d => specIdeal ((tupleCenter n d).comap f)
    I (firstMark b) = coordinateIdeal x ∧ I .one = coordinateIdeal (fun a => x a - 1) ∧
    I (firstOther b) = ⊤ ∧ I .diagonal = affineDiagonal x := by
  intro I
  let v := fun i => firstValue b (x i)
  let k := fun _ : Fin n => b
  have hv : ∀ i, v i (k i) = 1 := fun i => first_value_pivot b (x i)
  have hz := tuple_marked_pullback f v k hv h (fun c => if c then 0 else 1) false rfl
  have hp := tuple_marked_pullback f v k hv h (fun c => if c then 1 else 0) true rfl
  have ho := tuple_marked_pullback f v k hv h (fun _ => 1) false rfl
  have hd := tuple_diagonal_pullback f v k hv h
  have ht : Ideal.span (Set.range (fun _ : Fin n => (1:R))) = ⊤ := by
    apply top_unique
    intro a _
    rw [←mul_one a]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self (0 : Fin n)))
  cases b
  · refine ⟨?_,?_,?_,?_⟩
    · simpa [I,tupleCenter,firstMark,v,firstValue,coordinateIdeal] using hz
    · simpa [I,tupleCenter,v,firstValue,coordinateIdeal] using ho
    · simpa [I,tupleCenter,firstOther,v,firstValue,coordinateIdeal,first_span_neg,ht] using hp
    · simpa [I,tupleCenter,v,firstValue,affineDiagonal] using hd
  · refine ⟨?_,?_,?_,?_⟩
    · simpa [I,tupleCenter,firstMark,v,firstValue,coordinateIdeal,first_span_neg] using hp
    · rw [coordinateIdeal,←first_span_neg]
      simpa [I,tupleCenter,v,firstValue] using ho
    · simpa [I,tupleCenter,firstOther,v,firstValue,coordinateIdeal,ht] using hz
    · change specIdeal ((tupleDiagonalIdeal n).comap f) = _
      rw [hd]
      simp only [v,firstValue,Bool.false_eq_true,↓reduceIte,one_mul,mul_one]
      rw [show (fun ij : Fin n × Fin n => x ij.2 - x ij.1) =
        (fun ij => -(x ij.1 - x ij.2)) by funext ij; ring]
      exact first_span_neg _


theorem first_common_chart [NeZero n] [Algebra ℚ R] [IsLocalRing R]
    (f : fieldBase R ⟶ (tupleSpace n).left)
    (hd : specIdeal ((tupleCenter n .diagonal).comap f) ≠ ⊤) :
    ∃ (b : Bool) (x : Fin n → R), ∀ i, f ≫ (tupleCoord i).left = firstLine b (x i) := by
  choose v k hv he using fun i => @normalized_projective_exists Bool R _ _ _
    (f ≫ (tupleCoord i).left)
  let J := specIdeal ((tupleCenter n .diagonal).comap f)
  have hm (i j : Fin n) : ¬ IsUnit (v i true * v j false - v i false * v j true) := by
    intro e
    apply hd
    apply top_unique
    intro a _
    have h : v i true * v j false - v i false * v j true ∈ J := by
      unfold J
      rw [tupleCenter,tuple_diagonal_pullback f v k hv he]
      exact Ideal.subset_span (Set.mem_range_self (i,j))
    obtain ⟨u,hu⟩ := e
    simpa [←hu,mul_assoc] using J.mul_mem_left (a * ↑u⁻¹) h
  let b := k 0
  have h (i : Fin n) : IsUnit (v i b) := by
    by_contra e
    have hi := hv i
    have h0 := hv 0
    have hc := hm i 0
    cases hq : k 0 <;> cases hr : k i <;> rw [hq] at h0 <;> rw [hr] at hi <;>
      simp [b,hq,hi,h0] at e hc
    · exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add
        (a := v i false * v 0 true) (b := 1 - v i false * v 0 true)
        (by rw [add_sub_cancel]; exact isUnit_one)).resolve_left
        (fun hh => e (isUnit_iff_exists_inv.mpr (by
          obtain ⟨z,hz⟩ := hh.exists_right_inv
          exact ⟨_,(mul_assoc _ _ _).symm.trans hz⟩))) |> hc
    · exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add
        (a := v i true * v 0 false) (b := 1 - v i true * v 0 false)
        (by rw [add_sub_cancel]; exact isUnit_one)).resolve_left
        (fun hh => e (isUnit_iff_exists_inv.mpr (by
          obtain ⟨z,hz⟩ := hh.exists_right_inv
          exact ⟨_,(mul_assoc _ _ _).symm.trans hz⟩))) |> fun hh => hc (by simpa [neg_sub] using hh.neg)
  choose u hu using fun i => (h i).exists_right_inv
  refine ⟨b,fun i => v i (!b) * u i,fun i => ?_⟩
  refine (he i).trans (normalized_projective_congr _ _ _ _ (hv i) (first_value_pivot b _) ?_)
  intro c
  have hn (j : Bool) : firstValue b (v i (!b) * u i) j = v i j * u i := by
    by_cases hj : j = b
    · subst j
      rw [first_value_pivot,hu]
    · have hj' : j = !b := (by decide : ∀ a c : Bool, a ≠ c → a = !c) j b hj
      rw [firstValue,ite_eq_right hj,hj']
  rw [hn,hn,hv,one_mul]

end SelmerRank.HigherRecord
