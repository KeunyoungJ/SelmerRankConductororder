import Conductor.GraphEtaleCrossings
import Mathlib.AlgebraicGeometry.AffineSpace

/-! The coordinate hyperplane condition in the affine-space notation
of the closed-point theorem. The index set can be empty. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph

variable {W : Scheme.{0}} {n : ℕ}
local notation "S" => Spec (CommRingCat.of ℚ)

theorem affine_coordinate_mem (y : PrimeSpectrum (PolynomialRing n)) (i : Fin n) :
    (AffineSpace.SpecIso (Fin n) (CommRingCat.of ℚ)).inv y ∈
      𝔸(Fin n; S).basicOpen (AffineSpace.coord S i) ↔ X i ∉ y.asIdeal := by
  let u := (AffineSpace.SpecIso (Fin n) (CommRingCat.of ℚ)).inv
  change y ∈ u ⁻¹ᵁ (𝔸(Fin n; S).basicOpen (AffineSpace.coord S i)) ↔ _
  rw [Scheme.preimage_basicOpen_top,AffineSpace.SpecIso_inv_appTop_coord,basicOpen_eq_of_affine]
  rfl

theorem affine_crossing_charts {f : W ⟶ S} {D : Set W} (h : HasEtaleCrossingCharts f D n) :
    ∀ x : W, ∃ (V : Scheme.{0}) (j : V ⟶ W), Etale j ∧ x ∈ Set.range j ∧
      ∃ (a : V ⟶ 𝔸(Fin n; S)) (J : Set (Fin n)), Etale a ∧
        a ≫ 𝔸(Fin n; S) ↘ S = j ≫ f ∧
        ∀ y, y ∈ j ⁻¹' D ↔ ∃ i ∈ J, a y ∉ 𝔸(Fin n; S).basicOpen (AffineSpace.coord S i) := by
  intro x
  obtain ⟨V,j,e,I,v,hj,he,hv,ho,_,hc⟩ := h x
  let u := (AffineSpace.SpecIso (Fin n) (CommRingCat.of ℚ)).inv
  refine ⟨V,j,inferInstance,⟨v,hv⟩,e ≫ u,I,inferInstance,?_,?_⟩
  · rw [Category.assoc,AffineSpace.SpecIso_inv_over]
    exact ho
  · intro y
    rw [hc]
    let p : PrimeSpectrum (PolynomialRing n) := e y
    change p ∈ PrimeSpectrum.zeroLocus {∏ i ∈ I, X i} ↔ _
    rw [PrimeSpectrum.mem_zeroLocus,Set.singleton_subset_iff]
    change (∏ i ∈ I, X i) ∈ p.asIdeal ↔ _
    rw [p.isPrime.prod_mem_iff]
    constructor
    · rintro ⟨i,hi,hmem⟩
      exact ⟨i,hi,fun hz => (affine_coordinate_mem p i).mp hz hmem⟩
    · rintro ⟨i,hi,hmem⟩
      exact ⟨i,hi,of_not_not fun hz => hmem ((affine_coordinate_mem p i).mpr hz)⟩

end SelmerRank.HigherRecord
