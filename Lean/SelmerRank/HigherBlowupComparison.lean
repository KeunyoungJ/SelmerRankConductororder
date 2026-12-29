import SelmerRank.HigherCartierOpen
import SelmerRank.HigherStrictDiagonal

/-! The remaining existence input is the Cartier universal property of
the integral blowup of an ideal with dense complement. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
open Scheme.IdealSheafData
variable {T B : Scheme.{0}} {n : ℕ} [NeZero n]

def CartierBlowupExists : Prop :=
  ∀ (Y : Scheme.{0}) [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    (I : Y.IdealSheafData), Dense (centerComplement I : Set Y) →
      ∃ (W : Scheme.{0}) (q : W ⟶ Y), AlgebraicGeometry.IsIntegral W ∧
        IsProper q ∧ CartierUniversal I q

theorem center_dense_of_pullback [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral T]
    (I : B.IdealSheafData) (f : T ⟶ B) (h : stalkPrincipal (I.comap f)) :
    Dense (centerComplement I : Set B) := by
  obtain ⟨x,hx⟩ := (center_complement_dense _ h).nonempty
  have he : f x ∈ centerComplement I := by
    intro e
    apply hx
    change x ∈ (I.comap f).support
    rw [support_comap]
    exact e
  have hg : genericPoint B ∈ centerComplement I :=
    (genericPoint_specializes (f x)).mem_open (centerComplement I).2 he
  rw [dense_iff_closure_eq]
  exact Set.eq_univ_of_univ_subset ((genericPoint_spec B).def.ge.trans
    (closure_mono (Set.singleton_subset_iff.mpr hg)))

theorem cartier_blowup_dominant [AlgebraicGeometry.IsIntegral B] {q : T ⟶ B}
    {I : B.IdealSheafData} (h : CartierUniversal I q) (hd : Dense (centerComplement I : Set B)) :
    IsDominant q := by
  have hc : affineCartier (I.comap (centerComplement I).ι) := by
    rw [center_complement_pullback]
    intro t
    obtain ⟨_,⟨V,hV,rfl⟩,ht,_⟩ := (centerComplement I).toScheme.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ t) isOpen_univ
    exact ⟨⟨V,hV⟩,ht,1,one_mem _,by simp⟩
  obtain ⟨g,hg,_⟩ := h.universal _ hc
  let : IsDominant (g ≫ q) := hg.symm ▸ Opens.isDominant_ι hd
  exact IsDominant.of_comp g q


theorem first_center_dense (n : ℕ) [NeZero n] :
    Dense (centerComplement (firstCenters n) : Set (tupleSpace n).left) := by
  let : AlgebraicGeometry.IsIntegral lineSpace.left := line_integral
  let : AlgebraicGeometry.IsIntegral (tupleSpace n).left := tuple_integral n
  exact center_dense_of_pullback _ _ (first_centers_principal (first_diagonal_admissible n))

theorem first_residual_dense [AlgebraicGeometry.IsIntegral B] (hn : 2 ≤ n)
    {π : B ⟶ (tupleSpace n).left} (hπ : FirstUniversal π)
    (δ : lineSpace.left ⟶ B) [IsClosedImmersion δ] (hδ : δ ≫ π = (tupleDiagonal n).left) :
    Dense (centerComplement δ.ker : Set B) := by
  let : AlgebraicGeometry.IsIntegral lineSpace.left := line_integral
  let : AlgebraicGeometry.IsIntegral (scheme n) := integral hn
  let : AlgebraicGeometry.IsIntegral (Over.mk (toSpec n)).left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral (scheme n))
  have hp := graph_principal_centers n
  obtain ⟨g,hg⟩ := hπ.lift (graphTuple n).left (fun t d _ => hp t d)
  exact center_dense_of_pullback _ g (first_pullback_principal _ (first_global_product hπ δ hδ)
    g (by rw [hg]; exact hp))

omit [NeZero n] in
theorem tuple_char_zero [AlgebraicGeometry.IsIntegral T] (ρ : T ⟶ (tupleSpace n).left) :
    CharZero T.functionField := by
  let : Algebra ℚ T.functionField :=
    (Spec.preimage (genericMap T ≫ ρ ≫ (tupleSpace n).hom)).hom.toAlgebra
  exact algebraRat.charZero _


theorem cartier_double_model (h : CartierBlowupExists) (hn : 2 ≤ n) :
    ∃ (B W : Scheme.{0}) (π : B ⟶ (tupleSpace n).left) (δ : lineSpace.left ⟶ B)
      (q : W ⟶ B), AlgebraicGeometry.IsIntegral B ∧ AlgebraicGeometry.IsIntegral W ∧
      IsProper π ∧ IsProper q ∧ CartierUniversal (firstCenters n) π ∧ IsClosedImmersion δ ∧
      δ ≫ π = (tupleDiagonal n).left ∧ CartierUniversal δ.ker q ∧
      ∃ e : scheme n ≅ W, e.hom ≫ q ≫ π = (graphTuple n).left ∧
        e.inv ≫ (graphTuple n).left = q ≫ π := by
  let : AlgebraicGeometry.IsIntegral (tupleSpace n).left := tuple_integral n
  let : AlgebraicGeometry.IsIntegral lineSpace.left := line_integral
  let : IsProper (tupleSpace n).hom := tuple_proper n
  let : IsLocallyNoetherian (tupleSpace n).left :=
    LocallyOfFiniteType.isLocallyNoetherian (tupleSpace n).hom
  obtain ⟨B,π,hB,hp,hπ⟩ := h _ (firstCenters n) (first_center_dense n)
  let : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian π
  have h₁ := cartier_first_universal hπ
  obtain ⟨δ,hc,hδ⟩ := first_diagonal_lift h₁
  have he := first_residual_dense hn h₁ δ hδ
  obtain ⟨W,q,hW,hq,h₂⟩ := h B δ.ker he
  let : IsDominant q := cartier_blowup_dominant h₂ he
  let : CharZero W.functionField := tuple_char_zero (q ≫ π)
  exact ⟨B,W,π,δ,q,hB,hW,hp,hq,hπ,hc,hδ,h₂,double_model_iso hn h₁ δ hδ (cartier_second_universal h₂)⟩


theorem graph_diagonal_pullback [AlgebraicGeometry.IsIntegral (scheme n)]
    {π : B ⟶ (tupleSpace n).left} (δ : lineSpace.left ⟶ B)
    (h : (tupleCenter n .diagonal).comap π = (firstCenters n).comap π * δ.ker)
    (g : scheme n ⟶ B) (hg : g ≫ π = (graphTuple n).left) :
    δ.ker.comap g = exceptionalIdeal n := by
  have hp := first_pullback_product δ.ker h g
  rw [hg,←graphCenter,graph_center_product,firstCenters,ideal_comap_mul,ideal_comap_mul] at hp
  let : AlgebraicGeometry.IsIntegral (Over.mk (toSpec n)).left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral (scheme n))
  have hc := first_centers_principal (ρ := (graphTuple n).left)
    (fun t d _ => graph_principal_centers n t d)
  apply stalk_ideal_ext
  intro t
  obtain ⟨a,ha,ea⟩ := hc t
  rw [firstCenters,ideal_comap_mul,ideal_comap_mul] at ea
  apply (Ideal.span_singleton_mul_right_inj ha).mp
  rw [←ea,←stalk_ideal_mul,←stalk_ideal_mul]
  exact congrArg (fun I => stalkIdeal I t) hp.symm

end SelmerRank.HigherRecord
