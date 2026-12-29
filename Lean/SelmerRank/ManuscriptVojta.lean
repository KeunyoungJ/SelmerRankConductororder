import SelmerRank.HigherFieldContact
import SelmerRank.HigherFieldRadical

/-! Vojta's inequality on the double blowup model. The local extension test uses the
closure of the full boundary, including the second exceptional divisor. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]

/-- The marked divisor in S pulls back to its reduced inverse image
plus the second exceptional divisor. The two blowups are compared
over the tuple space and the comparison preserves the base field. -/
theorem manuscript_graph_boundary (K : Type) [Field K] [NumberField K]
    (h : CartierBlowupExists) (hn : 3 ≤ n) :
    ∃ (B W : Scheme.{0}) (π : B ⟶ (tupleSpace n).left) (δ : lineSpace.left ⟶ B)
      (q : W ⟶ B), CartierUniversal (firstCenters n) π ∧ IsClosedImmersion δ ∧
      δ ≫ π = (tupleDiagonal n).left ∧ CartierUniversal δ.ker q ∧
      let ρ := q ≫ π
      let r := pullback.fst (ρ ≫ (tupleSpace n).hom) (fieldProjection K)
      ∃ u : fieldGraph K n ≅ pullback (ρ ≫ (tupleSpace n).hom) (fieldProjection K),
        u.hom ≫ r ≫ ρ = pullback.fst _ _ ≫ (graphTuple n).left ∧
        u.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
        fieldFullSupport K n = u.hom ⁻¹'
          (((tupleMarks n).comap (r ≫ ρ)).radical * δ.ker.comap (r ≫ q)).support := by
  have hn' : 2 ≤ n := by omega
  obtain ⟨B, W, π, δ, q, hB, _, _, _, hπ, hc, hd, hq, e, he, _⟩ :=
    cartier_double_model h hn'
  let : AlgebraicGeometry.IsIntegral lineSpace.left := line_integral
  have hp := first_global_product (cartier_first_universal hπ) δ hd
  obtain ⟨u, hu, hs⟩ := field_model_iso K (q ≫ π) e he
  refine ⟨B, W, π, δ, q, hπ, hc, hd, hq, u, ?_, hs, ?_⟩
  · rw [← Category.assoc, hu, Category.assoc, he]
  · rw [← field_boundary_exact K hn' δ hp q e he, field_full_support_eq]
    let r := pullback.fst ((q ≫ π) ≫ (tupleSpace n).hom) (fieldProjection K)
    have hd' : ((fullIdeal n).comap (r ≫ e.inv)).comap u.hom =
        (fullIdeal n).comap (pullback.fst (toSpec n) (fieldProjection K)) := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Category.assoc, hu,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← hd', Scheme.IdealSheafData.support_comap]
    rfl

/-- The integral section at a finite prime meets the reduced boundary. -/
def sectionBoundaryHit (v : FinitePrime K) (P : fieldBase K ⟶ fieldGraph K n) : Prop :=
  ∃ s : fieldBase (PrimeValuationRing v) ⟶ integralFieldGraph K n,
    s ≫ pullback.snd _ _ = localIntegerProjection v ∧
    localGraphGeneric v ≫ s = P ≫ fieldGeneric K n ∧
    s (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈
      closure (fieldGeneric K n '' fieldFullSupport K n)

/-- Count a finite prime once if the specialization meets the full boundary.
The fixed prime `v₀` belongs to the excluded set. -/
def sectionTruncatedCount (v₀ : FinitePrime K) (P : fieldBase K ⟶ fieldGraph K n) : ℝ :=
  ∑ᶠ v : FinitePrime K, if v ≠ v₀ ∧ sectionBoundaryHit v P then Real.log (primeNorm v) else 0

/-- The logarithmic height scaled by the absolute degree of `K`. -/
def sectionHeight (w : ProjectiveWeight) (P : fieldBase K ⟶ fieldGraph K n) : ℝ :=
  fieldDifferenceHeight (w.bundle n).difference (P ≫ pullback.fst _ _)

/-- Vojta's inequality for all K-sections on the graph model, with
degree-scaled heights. The exceptional set may contain the boundary. -/
def ManuscriptVojta (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ v₀ : FinitePrime K, ∀ (n : ℕ) [NeZero n], 3 ≤ n →
    ∀ τ : ℚ, 0 < τ → ∃ (Z : Set (fieldGraph K n)) (C : ℝ),
      IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ P : fieldBase K ⟶ fieldGraph K n, P ≫ pullback.snd _ _ = 𝟙 _ →
        P (IsLocalRing.closedPoint K) ∉ Z → P (IsLocalRing.closedPoint K) ∉ fieldFullSupport K n →
        sectionHeight ((Conductor.Diagonal.Graph.logWeight n).tensor diagonalWeight) P ≤
          sectionTruncatedCount v₀ P + (τ:ℝ) * sectionHeight baseWeight P + C

omit [NeZero n] in
theorem section_hit_graph (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) :
    sectionBoundaryHit v (fieldGraphLift x hx) ↔ fieldFullHit v x hx := by
  constructor
  · rintro ⟨s, hs, hg, ht⟩
    rw [local_field_section_unique v x hx s hs hg] at ht
    exact ht
  · exact fun ht => ⟨localFieldSection v x hx, pullback.lift_snd _ _ _,
      local_field_section v x hx, ht⟩

omit [NeZero n] in
theorem section_count_graph (v₀ : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) :
    sectionTruncatedCount v₀ (fieldGraphLift x hx) = fullCount v₀ x hx := by
  rw [← field_full_count_eq]
  unfold sectionTruncatedCount fieldFullCount
  simp only [section_hit_graph]

theorem section_height_graph (w : ProjectiveWeight) (x : Fin n → K) (hx : affine x ≠ 0) :
    sectionHeight w (fieldGraphLift x hx) = graphHeightK w x hx := by
  rw [graph_height_K, sectionHeight, field_graph_lift]

/-- Restrict the inequality to the lifts used by the spacing argument. -/
theorem graph_vojta_of_manuscript (h : ManuscriptVojta K) : GraphVojtaOffBoundary K := by
  obtain ⟨v₀, h⟩ := h
  refine ⟨v₀, fun n _ hn τ ht => ?_⟩
  obtain ⟨Z, C, hc, hp, he⟩ := h n hn τ ht
  refine ⟨Z, C, hc, hp, fun x hx hz ho => ?_⟩
  have hP := he (fieldGraphLift x hx) (pullback.lift_snd _ _ _) hz ho
  rwa [section_count_graph, section_height_graph, section_height_graph] at hP

end SelmerRank.HigherRecord
