import SelmerRank.HigherFieldContact
import SelmerRank.HigherCountingBase

/-! The unexcluded prime sum for the empty counting set over K.
The comparison only needs finiteness away from the full boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits IsDedekindDomain
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

abbrev fieldCountingRing (K : Type) [Field K] [NumberField K] :=
  (∅ : Set (HeightOneSpectrum (𝓞 K))).integer K

theorem field_counting_equivalence (K : Type) [Field K] [NumberField K] :
    ∃ e : 𝓞 K ≃+* fieldCountingRing K,
      (fieldCountingRing K).val.toRingHom.comp e.toRingHom = algebraMap (𝓞 K) K := by
  unfold fieldCountingRing
  rw [IsDedekindDomain.integer_empty]
  exact ⟨(Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 K) K)).symm.toRingEquiv,rfl⟩

def fieldCountingEquiv (K : Type) [Field K] [NumberField K] : 𝓞 K ≃+* fieldCountingRing K :=
  (field_counting_equivalence K).choose

def fieldCountingIso (K : Type) [Field K] [NumberField K] :
    fieldBase (fieldCountingRing K) ≅ fieldBase (𝓞 K) :=
  Scheme.Spec.mapIso (fieldCountingEquiv K).toCommRingCatIso.op

theorem field_counting_generic (K : Type) [Field K] [NumberField K] :
    Spec.map (CommRingCat.ofHom (fieldCountingRing K).val.toRingHom) ≫
      (fieldCountingIso K).hom = genericProjection K := by
  change Spec.map (CommRingCat.ofHom (fieldCountingRing K).val.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (fieldCountingEquiv K).toRingHom) = _
  rw [←Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  change (fieldCountingRing K).val.toRingHom.comp (fieldCountingEquiv K).toRingHom = algebraMap (𝓞 K) K
  exact (field_counting_equivalence K).choose_spec

theorem field_counting_fibre (K : Type) [Field K] [NumberField K] (n : ℕ) :
    IsPullback (fieldGeneric K n) (pullback.snd _ _)
      (pullback.snd (integralToSpec n) (integerProjection K) ≫ (fieldCountingIso K).inv)
      (Spec.map (CommRingCat.ofHom (fieldCountingRing K).val.toRingHom)) := by
  apply (field_generic_pullback K n).of_iso' (Iso.refl _) (Iso.refl _) (Iso.refl _) (fieldCountingIso K)
  · simp
  · simp
  · simp
  · simpa using (field_counting_generic K).symm


def modelBoundaryHit (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) : Prop :=
  ∃ s : fieldBase (PrimeValuationRing v) ⟶ integralFieldGraph K n,
    localGraphGeneric v ≫ s = fieldGraphLift x hx ≫ fieldGeneric K n ∧
    s (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈
      closure (fieldGeneric K n '' fieldFullSupport K n)

theorem model_boundary_hit (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) :
    modelBoundaryHit v x hx ↔ fieldFullHit v x hx := by
  constructor
  · rintro ⟨s,hs,hm⟩
    let p := pullback.fst (integralToSpec n) (integerProjection K)
    have he : localGraphGeneric v ≫ s ≫ p = fieldGraphMorphism x hx ≫ genericEmbedding n := by
      rw [←Category.assoc,hs,Category.assoc,field_generic_fst,←Category.assoc,
        field_graph_lift]
    have hq : s ≫ p ≫ integralToSpec n = Spec.map (CommRingCat.ofHom (Int.castRingHom _)) := by
      apply Spec.preimage_injective
      exact CommRingCat.hom_ext (RingHom.ext_int _ _)
    have heq := localGraphSection_unique v x hx (s ≫ p) hq he
    rw [field_full_hit_iff,←heq]
    rw [field_full_closure] at hm
    exact hm
  · intro h
    obtain ⟨s,_,hs,hm⟩ := (field_full_hit_exists v x hx).mp h
    exact ⟨s,hs,hm⟩


def fieldModelFullCount (x : Fin n → K) (hx : affine x ≠ 0) : ℝ :=
  ∑ᶠ v : FinitePrime K, if modelBoundaryHit v x hx then Real.log (primeNorm v) else 0

theorem field_model_count_bound [NeZero n] (v₀ : FinitePrime K) (x : Fin n → K)
    (hx : affine x ≠ 0) (ho : graphPointK x hx ∉ fieldFullSupport K n) :
    fieldModelFullCount x hx ≤ fieldFullCount v₀ x hx + Real.log (primeNorm v₀) := by
  rw [field_full_member] at ho
  have hr : ∀ i, x i ≠ 0 ∧ x i ≠ 1 := fun i =>
    ⟨fun hi => ho (.inl ⟨i,.inl hi⟩),fun hi => ho (.inl ⟨i,.inr hi⟩)⟩
  have hd : ∃ i j, x i ≠ x j := by
    by_contra h
    exact ho (.inr fun i j => by_contra fun hh => h ⟨i,j,hh⟩)
  let T := (full_contact_finite v₀ x hx hr hd).toFinset
  have ht (v : FinitePrime K) : v ∈ T ↔ v ≠ v₀ ∧ fieldFullHit v x hx :=
    (Set.Finite.mem_toFinset _).trans (and_congr_right fun _ => (field_full_hit_iff v x hx).symm)
  have hv : v₀ ∉ T := fun he => (ht _).mp he |>.1 rfl
  unfold fieldModelFullCount fieldFullCount
  rw [finsum_eq_sum_of_support_subset _ (s := insert v₀ T) (by
    intro v h
    by_cases e : v = v₀
    · exact Finset.mem_insert.mpr (.inl e)
    have hh : modelBoundaryHit v x hx := Classical.byContradiction fun hn => h (ite_eq_right hn)
    exact Finset.mem_insert.mpr (.inr ((ht _).mpr ⟨e,(model_boundary_hit v x hx).mp hh⟩))),
    finsum_eq_sum_of_support_subset _ (s := T) (fun v h =>
      (ht v).mpr (Classical.byContradiction fun he => h (ite_eq_right he))),Finset.sum_insert hv]
  rw [add_comm]
  refine add_le_add (le_of_eq (Finset.sum_congr rfl fun v h => ?_)) ?_
  · rw [ite_eq_left ((model_boundary_hit _ _ _).mpr ((ht _).mp h).2),ite_eq_left ((ht _).mp h)]
  · split
    · exact le_rfl
    · exact Real.log_nonneg (primeNorm_gt_one v₀).le


theorem field_graph_section (x : Fin n → K) (hx : affine x ≠ 0) :
    fieldGraphLift x hx ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _

theorem field_graph_mono (x : Fin n → K) (hx : affine x ≠ 0) :
    Mono (fieldGraphLift x hx) :=
  ⟨fun g h e => by
    have he := congrArg (fun f => f ≫ pullback.snd (toSpec n) (fieldProjection K)) e
    rw [Category.assoc,Category.assoc,field_graph_section,Category.comp_id,Category.comp_id] at he
    exact he⟩

def normalizedGraphHeight (w : ProjectiveWeight) (n : ℕ) [NeZero n] (K : Type)
    [Field K] [NumberField K] (y : fieldGraph K n) : ℝ :=
  absoluteDifferenceHeight (atlas n) (w.bundle n).difference
    (pullback.fst (toSpec n) (fieldProjection K) y)

theorem field_vojta_normalization [NeZero n] (v₀ : FinitePrime K) (τ : ℚ)
    (x : Fin n → K) (hx : affine x ≠ 0) (ho : graphPointK x hx ∉ fieldFullSupport K n)
    (C : ℝ) (h :
      let H := normalizedGraphHeight ((Conductor.Diagonal.Graph.logWeight n).tensor diagonalWeight) n K
      let L := normalizedGraphHeight baseWeight n K
      let d : ℝ := Module.finrank ℚ K
      H (graphPointK x hx) ≤ Real.log |(NumberField.discr K : ℝ)| / d +
        fieldModelFullCount x hx / d + (τ:ℝ) * L (graphPointK x hx) + C) :
    graphHeightK ((Conductor.Diagonal.Graph.logWeight n).tensor diagonalWeight) x hx ≤
      fullCount v₀ x hx + (τ:ℝ) * graphHeightK baseWeight x hx +
        (Real.log |(NumberField.discr K : ℝ)| + Real.log (primeNorm v₀) +
          (Module.finrank ℚ K:ℝ) * C) := by
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 < d := by unfold d; exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
  have ht := mul_le_mul_of_nonneg_left h hd.le
  rw [mul_add,mul_add,mul_add,mul_div_cancel₀ _ hd.ne',mul_div_cancel₀ _ hd.ne'] at ht
  have hc := field_model_count_bound v₀ x hx ho
  rw [field_full_count_eq] at hc
  unfold graphHeightK
  dsimp only [normalizedGraphHeight] at ht
  linarith


theorem graph_vojta_of_normalized (v₀ : FinitePrime K)
    (h : ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ τ : ℚ, 0 < τ →
      ∃ (Z : Set (fieldGraph K n)) (C : ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧
        ∀ (x : Fin n → K) (hx : affine x ≠ 0), graphPointK x hx ∉ Z →
        graphPointK x hx ∉ fieldFullSupport K n →
        let H := normalizedGraphHeight ((Conductor.Diagonal.Graph.logWeight n).tensor diagonalWeight) n K
        let L := normalizedGraphHeight baseWeight n K
        let d : ℝ := Module.finrank ℚ K
        H (graphPointK x hx) ≤ Real.log |(NumberField.discr K : ℝ)| / d +
          fieldModelFullCount x hx / d + (τ:ℝ) * L (graphPointK x hx) + C) :
    GraphVojtaOffBoundary K := by
  refine ⟨v₀,fun n _ hn τ hτ => ?_⟩
  obtain ⟨Z,C,hZ,hp,he⟩ := h n hn τ hτ
  refine ⟨Z, Real.log |(NumberField.discr K : ℝ)| + Real.log (primeNorm v₀) +
    (Module.finrank ℚ K:ℝ) * C,hZ,hp,fun x hx hZ' ho => ?_⟩
  exact field_vojta_normalization v₀ τ x hx ho C (he x hx hZ' ho)

end SelmerRank.HigherRecord
