import SelmerRank.HigherTupleIntegral

/-! The diagonal lift is the scheme-theoretic closure of its restriction
to the complement of the marked center. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
open Scheme.IdealSheafData
variable {n : ℕ} [NeZero n] {T B : Scheme.{0}}

def centerComplement (I : T.IdealSheafData) : T.Opens :=
  ⟨(I.support : Set T)ᶜ,I.support.isClosed.isOpen_compl⟩

theorem center_complement_pullback (I : T.IdealSheafData) :
    I.comap (centerComplement I).ι = ⊤ := by
  rw [←support_eq_bot_iff,support_comap]
  apply SetLike.coe_injective
  change (fun x : centerComplement I => (x : T)) ⁻¹' (I.support : Set T) = ∅
  exact Set.eq_empty_iff_forall_notMem.mpr fun x => x.property

theorem center_complement_dense [AlgebraicGeometry.IsIntegral T] (I : T.IdealSheafData)
    (h : stalkPrincipal I) : Dense (centerComplement I : Set T) := by
  let t := genericPoint T
  have hg : I.comap (genericMap T) = ⊤ := by
    obtain ⟨g,hg,he⟩ := h t
    apply spec_ideal_injective
    change stalkIdeal I t = specIdeal ⊤
    rw [he]
    have hu : IsUnit g := isUnit_iff_ne_zero.mpr hg
    rw [Ideal.span_singleton_eq_top.mpr hu]
    simp [specIdeal,Ideal.map_top]
  have ht : t ∈ centerComplement I := by
    have e : (I.comap (genericMap T)).support = ⊥ := by rw [support_eq_bot_iff]; exact hg
    rw [support_comap] at e
    intro h'
    have hc : IsLocalRing.closedPoint (T.presheaf.stalk t) ∈ (⊥ : TopologicalSpace.Closeds (fieldBase T.functionField)) := by
      rw [←e]
      change T.fromSpecStalk t (IsLocalRing.closedPoint _) ∈ I.support
      rw [Scheme.fromSpecStalk_closedPoint]
      exact h'
    exact hc
  rw [dense_iff_closure_eq]
  exact Set.eq_univ_of_univ_subset ((genericPoint_spec T).def.ge.trans
    (closure_mono (Set.singleton_subset_iff.mpr ht)))


theorem center_complement_closure [AlgebraicGeometry.IsIntegral T] (I : T.IdealSheafData)
    (h : stalkPrincipal I) (f : T ⟶ B) :
    ((centerComplement I).ι ≫ f).ker = f.ker := by
  let : IsDominant (centerComplement I).ι := Opens.isDominant_ι (center_complement_dense I h)
  let : IsSchemeTheoreticallyDominant (centerComplement I).ι :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  rw [Scheme.Hom.ker_comp,Scheme.Hom.ker_eq_bot,map_bot]

theorem diagonal_strict_transform (δ : lineSpace.left ⟶ B) {π : B ⟶ (tupleSpace n).left}
    (hδ : δ ≫ π = (tupleDiagonal n).left) :
    let I := (firstCenters n).comap (tupleDiagonal n).left
    ((centerComplement I).ι ≫ δ).ker = δ.ker ∧
      (firstCenters n).comap (((centerComplement I).ι ≫ δ) ≫ π) = ⊤ := by
  intro I
  let : AlgebraicGeometry.IsIntegral lineSpace.left := line_integral
  refine ⟨center_complement_closure _ (first_centers_principal (first_diagonal_admissible n)) δ,?_⟩
  rw [Category.assoc,hδ,comap_comp]
  exact center_complement_pullback I

end SelmerRank.HigherRecord
