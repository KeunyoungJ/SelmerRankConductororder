import SelmerRank.SelmerGroup
import SelmerRank.CocycleFields

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) (m : ℕ)

def torsionField : IntermediateField K (AlgebraicClosure K) := cocycleField (0 : TorsionCocycle W m)

theorem torsionField_finite [Finite (GeometricTorsion W m)] :
    FiniteDimensional K (torsionField W m) ∧ IsGalois K (torsionField W m) :=
  cocycleField_finite_galois _

theorem torsionField_fixed [Finite (GeometricTorsion W m)] (σ : GaloisAut K) :
    σ ∈ (torsionField W m).fixingSubgroup ↔ ∀ P : GeometricTorsion W m, galoisPointMap W σ P.val = P.val := by
  rw [torsionField,cocycleField_fixingSubgroup,mem_cocyclePerm_ker_iff]
  simp

/-- A geometric point rational over the fixed field, expressed in the
original algebraic closure. -/
def torsionFieldPointMap : (W⁄(torsionField W m)).toAffine.Point →+ GeometricPoints W :=
  Affine.Point.map (W' := W) (torsionField W m).val

omit [NumberField K] in
theorem torsionField_contains_points (P : GeometricTorsion W m) :
    ∃ Q : (W⁄(torsionField W m)).toAffine.Point, m • Q = 0 ∧ torsionFieldPointMap W m Q = P.val := by
  have hf : ∀ σ ∈ (cocyclePerm (0 : TorsionCocycle W m)).ker, galoisPointMap W σ P.val = P.val :=
    fun σ hσ => ((mem_cocyclePerm_ker_iff _ _).mp hσ).2 P
  obtain ⟨Q,hQ⟩ : ∃ Q : (W⁄(torsionField W m)).toAffine.Point,
      torsionFieldPointMap W m Q = P.val := by
    generalize hP : P.val = Q at *
    cases Q with
    | zero => exact ⟨0,map_zero _⟩
    | some x y hxy =>
      have hx : x ∈ torsionField W m := by
        unfold torsionField cocycleField
        rw [IntermediateField.mem_fixedField_iff]
        intro σ hσ
        exact (Affine.Point.some.inj (hf σ hσ)).1
      have hy : y ∈ torsionField W m := by
        unfold torsionField cocycleField
        rw [IntermediateField.mem_fixedField_iff]
        intro σ hσ
        exact (Affine.Point.some.inj (hf σ hσ)).2
      let a : torsionField W m := ⟨x,hx⟩
      let b : torsionField W m := ⟨y,hy⟩
      have hn : (W⁄(torsionField W m)).toAffine.Nonsingular a b := by
        apply ((W⁄(torsionField W m)).toAffine.baseChange_nonsingular (Algebra.ofId (torsionField W m) (AlgebraicClosure K)).injective a b).mp
        change ((W⁄(torsionField W m)).baseChange (AlgebraicClosure K)).toAffine.Nonsingular a.val b.val
        have hh : (W⁄(torsionField W m))⁄(AlgebraicClosure K) = W⁄(AlgebraicClosure K) :=
          map_baseChange W (Algebra.ofId (torsionField W m) (AlgebraicClosure K))
        rw [hh]
        exact hxy
      exact ⟨.some a b hn,rfl⟩
  refine ⟨Q,?_,hQ⟩
  apply (Affine.Point.map_injective (W' := W) (torsionField W m).val)
  change torsionFieldPointMap W m (m • Q) = torsionFieldPointMap W m 0
  rw [map_nsmul,map_zero,hQ]
  exact P.property

theorem torsionField_minimal [Finite (GeometricTorsion W m)]
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : ∀ P : GeometricTorsion W m, ∃ Q : (W⁄L).toAffine.Point,
      Affine.Point.map (W' := W) L.val Q = P.val) :
    torsionField W m ≤ L := by
  have hfix : L.fixingSubgroup ≤ (torsionField W m).fixingSubgroup := by
    intro σ hσ
    apply (torsionField_fixed W m σ).mpr
    intro P
    obtain ⟨Q,hQ⟩ := hL P
    rw [← hQ]
    cases Q with
    | zero => rfl
    | some x y hxy =>
      change Affine.Point.some (σ x.val) (σ y.val) _ = Affine.Point.some x.val y.val _
      exact Affine.Point.some.injEq .. |>.mpr ⟨hσ x,hσ y⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup L,← InfiniteGalois.fixedField_fixingSubgroup (torsionField W m)]
  exact IntermediateField.fixedField_antitone hfix

end SelmerRank
