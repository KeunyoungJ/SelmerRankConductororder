import SelmerRank.HigherFieldCrossings

/-! Translate the polynomial equations of a crossing chart into the
coordinate hyperplanes of relative affine space. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {W : Scheme.{0}}

def coordinateCrossings {S : Scheme.{0}} (f : W ⟶ S) (D : Set W) (n : ℕ) : Prop :=
  ∀ x : W, ∃ (V : Scheme.{0}) (j : V ⟶ W) (e : V ⟶ 𝔸(Fin n; S))
    (I : Finset (Fin n)) (v : V),
    IsOpenImmersion j ∧ Etale e ∧ j v = x ∧ e ≫ 𝔸(Fin n; S) ↘ S = j ≫ f ∧
      (∀ i ∈ I, e v ∉ (𝔸(Fin n; S)).basicOpen (AffineSpace.coord S i)) ∧
      ∀ y : V, j y ∈ D ↔ ∃ i ∈ I, e y ∉ (𝔸(Fin n; S)).basicOpen (AffineSpace.coord S i)

theorem affine_space_coordinate (R : CommRingCat.{0}) (x : Spec (CommRingCat.of (MvPolynomial (Fin n) R)))
    (i : Fin n) :
    (AffineSpace.SpecIso (Fin n) R).inv x ∉
      (𝔸(Fin n; Spec R)).basicOpen (AffineSpace.coord (Spec R) i) ↔ X i ∈ x.asIdeal := by
  let f := (AffineSpace.SpecIso (Fin n) R).inv
  change x ∉ f ⁻¹ᵁ (𝔸(Fin n; Spec R)).basicOpen (AffineSpace.coord (Spec R) i) ↔ _
  rw [Scheme.preimage_basicOpen_top,AffineSpace.SpecIso_inv_appTop_coord,basicOpen_eq_of_affine]
  exact not_not


theorem coordinate_crossings_of_charts (R : CommRingCat.{0}) (f : W ⟶ Spec R) (D : Set W)
    (h : ∀ x : W, ∃ (V : Scheme.{0}) (j : V ⟶ W)
      (e : V ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) R))) (I : Finset (Fin n)) (v : V),
      IsOpenImmersion j ∧ Etale e ∧ j v = x ∧
      e ≫ Spec.map (CommRingCat.ofHom C) = j ≫ f ∧
      (∀ i ∈ I, X i ∈ (e v).asIdeal) ∧
      j ⁻¹' D = e ⁻¹' PrimeSpectrum.zeroLocus {∏ i ∈ I, X i}) :
    coordinateCrossings f D n := by
  intro x
  obtain ⟨V,j,e,I,v,hj,he,hv,hf,hi,hD⟩ := h x
  let a := (AffineSpace.SpecIso (Fin n) R).inv
  refine ⟨V,j,e ≫ a,I,v,hj,inferInstance,hv,?_,?_,?_⟩
  · rw [Category.assoc,AffineSpace.SpecIso_inv_over]
    exact hf
  · intro i hi'
    exact (affine_space_coordinate R (e v) i).mpr (hi i hi')
  · intro y
    have h' := Set.ext_iff.mp hD y
    change j y ∈ D ↔ e y ∈ PrimeSpectrum.zeroLocus _ at h'
    refine h'.trans ?_
    let p : PrimeSpectrum (MvPolynomial (Fin n) R) := e y
    change p ∈ PrimeSpectrum.zeroLocus {∏ i ∈ I, X i} ↔ _
    rw [PrimeSpectrum.mem_zeroLocus,Set.singleton_subset_iff]
    change (∏ i ∈ I, X i) ∈ p.asIdeal ↔ _
    rw [Ideal.IsPrime.prod_mem_iff]
    exact exists_congr fun i => and_congr_right fun _ => (affine_space_coordinate R (e y) i).symm



theorem rational_coordinate_crossings (hn : 2 ≤ n) [NeZero n] :
    coordinateCrossings (toSpec n) (fullSupport n) n := by
  have h := (full_vojta_pair hn).crossings
  rw [full_range] at h
  exact coordinate_crossings_of_charts (CommRingCat.of ℚ) _ _ h

theorem field_coordinate_crossings (K : Type) [Field K] [NumberField K] (hn : 2 ≤ n) :
    coordinateCrossings (pullback.snd (toSpec n) (fieldProjection K)) (fieldFullSupport K n) n :=
  coordinate_crossings_of_charts (CommRingCat.of K) _ _ (field_crossing_charts K hn)

end SelmerRank.HigherRecord
