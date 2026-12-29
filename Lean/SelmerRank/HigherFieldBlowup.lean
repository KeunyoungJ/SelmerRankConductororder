import SelmerRank.HigherTupleBoundary
import SelmerRank.HigherFieldContact

/-! The comparison over a number field, with the two exceptional
ideals and the reduced boundary identified via the projections. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
open Scheme.IdealSheafData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {B W : Scheme.{0}}

theorem field_model_iso (K : Type) [Field K] [NumberField K]
    (ρ : W ⟶ (tupleSpace n).left) (e : scheme n ≅ W) (he : e.hom ≫ ρ = (graphTuple n).left) :
    ∃ u : fieldGraph K n ≅ pullback (ρ ≫ (tupleSpace n).hom) (fieldProjection K),
      u.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ e.hom ∧
      u.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  have h : toSpec n ≫ 𝟙 _ = e.hom ≫ ρ ≫ (tupleSpace n).hom := by
    rw [Category.comp_id,←Category.assoc,he]
    exact (graphTuple n).w.symm
  let f := pullback.map (toSpec n) (fieldProjection K) (ρ ≫ (tupleSpace n).hom)
    (fieldProjection K) e.hom (𝟙 _) (𝟙 _) h (by simp)
  refine ⟨asIso f,?_,?_⟩
  · exact pullback.lift_fst _ _ _
  · rw [show (asIso f).hom = f from rfl]
    simp [f]


theorem graph_full_boundary [AlgebraicGeometry.IsIntegral (scheme n)]
    {π : B ⟶ (tupleSpace n).left} (δ : lineSpace.left ⟶ B)
    (h : (tupleCenter n .diagonal).comap π = (firstCenters n).comap π * δ.ker)
    (g : scheme n ⟶ B) (hg : g ≫ π = (graphTuple n).left) :
    let M : (scheme n).IdealSheafData := (firstCenters n).comap (graphTuple n).left
    let L : (scheme n).IdealSheafData := (tupleMarks n).comap (graphTuple n).left
    M ^ (n - 1) * fullIdeal n = L * δ.ker.comap g := by
  intro M L
  have he : L = M ^ (n - 1) * boundaryIdeal n := graph_marks_factor n
  rw [he,full_ideal_product,graph_diagonal_pullback δ h g hg,mul_assoc]

theorem field_full_support_eq (K : Type) [Field K] [NumberField K] (n : ℕ) :
    fieldFullSupport K n = ((fullIdeal n).comap (pullback.fst (toSpec n) (fieldProjection K))).support := by
  rw [support_comap,TopologicalSpace.Closeds.coe_preimage,←ker_subschemeι (fullIdeal n),
    Scheme.Hom.support_ker]
  change _ = (pullback.fst (toSpec n) (fieldProjection K)) ⁻¹'
    closure (Set.range (fullIdeal n).subschemeι)
  rw [full_range]
  exact congrArg (fun S : Set (scheme n) =>
    (pullback.fst (toSpec n) (fieldProjection K)) ⁻¹' S) (full_support_closed n).closure_eq.symm


theorem field_double_boundary (K : Type) [Field K] [NumberField K] (hn : 2 ≤ n)
    {π : B ⟶ (tupleSpace n).left} (δ : lineSpace.left ⟶ B)
    (h : (tupleCenter n .diagonal).comap π = (firstCenters n).comap π * δ.ker)
    (q : W ⟶ B) (e : scheme n ≅ W) (he : e.hom ≫ q ≫ π = (graphTuple n).left) :
    let ρ := q ≫ π
    let r := pullback.fst (ρ ≫ (tupleSpace n).hom) (fieldProjection K)
    let M := (firstCenters n).comap (r ≫ ρ)
    let L := (tupleMarks n).comap (r ≫ ρ)
    ∃ (u : fieldGraph K n ≅ pullback (ρ ≫ (tupleSpace n).hom) (fieldProjection K))
      (D : (pullback (ρ ≫ (tupleSpace n).hom) (fieldProjection K)).IdealSheafData),
      u.hom ≫ r = pullback.fst _ _ ≫ e.hom ∧
      u.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      M ^ (n - 1) * D = L * δ.ker.comap (r ≫ q) ∧
      fieldFullSupport K n = u.hom ⁻¹' (D.support : Set _) := by
  intro ρ r M L
  let : AlgebraicGeometry.IsIntegral (scheme n) := integral hn
  obtain ⟨u,hu,hu'⟩ := field_model_iso K ρ e he
  let D := (fullIdeal n).comap (r ≫ e.inv)
  refine ⟨u,D,hu,hu',?_,?_⟩
  · have hp := graph_full_boundary δ h (e.hom ≫ q) (by rw [Category.assoc,he])
    have hf : r ≫ e.inv ≫ (graphTuple n).left = r ≫ ρ := by
      rw [←he, Iso.inv_hom_id_assoc]
    have ht := congrArg (fun I => I.comap (r ≫ e.inv)) hp
    rw [ideal_comap_mul,ideal_comap_pow,ideal_comap_mul,←comap_comp,←comap_comp,←comap_comp,
      Category.assoc r e.inv (graphTuple n).left,hf,Category.assoc r e.inv (e.hom ≫ q),
      Iso.inv_hom_id_assoc] at ht
    exact ht
  · rw [field_full_support_eq]
    have hd : D.comap u.hom = (fullIdeal n).comap (pullback.fst (toSpec n) (fieldProjection K)) := by
      rw [show D = (fullIdeal n).comap (r ≫ e.inv) from rfl,←comap_comp,←Category.assoc,hu,
        Category.assoc,Iso.hom_inv_id,Category.comp_id]
    rw [←hd,support_comap]
    rfl


theorem field_cartier_model (K : Type) [Field K] [NumberField K]
    (h : CartierBlowupExists) (hn : 2 ≤ n) :
    ∃ (B W : Scheme.{0}) (π : B ⟶ (tupleSpace n).left) (δ : lineSpace.left ⟶ B)
      (q : W ⟶ B), AlgebraicGeometry.IsIntegral B ∧ AlgebraicGeometry.IsIntegral W ∧
      IsProper π ∧ IsProper q ∧ CartierUniversal (firstCenters n) π ∧ IsClosedImmersion δ ∧
      δ ≫ π = (tupleDiagonal n).left ∧ CartierUniversal δ.ker q ∧
      let ρ := q ≫ π
      let r := pullback.fst (ρ ≫ (tupleSpace n).hom) (fieldProjection K)
      let M := (firstCenters n).comap (r ≫ ρ)
      let L := (tupleMarks n).comap (r ≫ ρ)
      ∃ (u : fieldGraph K n ≅ pullback (ρ ≫ (tupleSpace n).hom) (fieldProjection K))
        (D : (pullback (ρ ≫ (tupleSpace n).hom) (fieldProjection K)).IdealSheafData),
        u.hom ≫ r ≫ ρ = pullback.fst _ _ ≫ (graphTuple n).left ∧
        u.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
        M ^ (n - 1) * D = L * δ.ker.comap (r ≫ q) ∧
        fieldFullSupport K n = u.hom ⁻¹' (D.support : Set _) := by
  obtain ⟨B,W,π,δ,q,hB,hW,hp₁,hp₂,hπ,hc,hδ,hq,e,he,_⟩ := cartier_double_model h hn
  let : AlgebraicGeometry.IsIntegral lineSpace.left := line_integral
  have hp := first_global_product (cartier_first_universal hπ) δ hδ
  obtain ⟨u,D,hu,hs,hr,hd⟩ := field_double_boundary K hn δ hp q e he
  refine ⟨B,W,π,δ,q,hB,hW,hp₁,hp₂,hπ,hc,hδ,hq,u,D,?_,hs,hr,hd⟩
  rw [←Category.assoc,hu,Category.assoc,he]

end SelmerRank.HigherRecord
