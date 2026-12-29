import SelmerRank.HigherVKSpacing

/-! The graph over a number field and its integral base change.
The field and local points are related by the pullback maps. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def fieldProjection (K : Type) [Field K] [NumberField K] : fieldBase K ⟶ rationalBase :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ K))

def integerProjection (K : Type) [Field K] [NumberField K] : fieldBase (𝓞 K) ⟶ integerBase :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (𝓞 K)))

def genericProjection (K : Type) [Field K] [NumberField K] : fieldBase K ⟶ fieldBase (𝓞 K) :=
  Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))

theorem generic_projection (K : Type) [Field K] [NumberField K] :
    genericProjection K ≫ integerProjection K = fieldProjection K ≫ genericBase := by
  apply Spec.preimage_injective
  exact CommRingCat.hom_ext (RingHom.ext_int _ _)

abbrev fieldGraph (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  pullback (toSpec n) (fieldProjection K)

abbrev integralFieldGraph (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  pullback (integralToSpec n) (integerProjection K)

def fieldGraphLift (x : Fin n → K) (hx : affine x ≠ 0) : fieldBase K ⟶ fieldGraph K n :=
  pullback.lift (fieldGraphMorphism x hx) (𝟙 _) (by
    rw [Category.id_comp]
    exact fieldGraphMorphism_over x hx)

theorem field_graph_lift (x : Fin n → K) (hx : affine x ≠ 0) :
    fieldGraphLift x hx ≫ pullback.fst _ _ = fieldGraphMorphism x hx :=
  pullback.lift_fst _ _ _

def fieldGeneric (K : Type) [Field K] [NumberField K] (n : ℕ) :
    fieldGraph K n ⟶ integralFieldGraph K n :=
  pullback.lift (pullback.fst _ _ ≫ genericEmbedding n) (pullback.snd _ _ ≫ genericProjection K) (by
    rw [Category.assoc,Category.assoc,(genericFiber_pullback n).w,generic_projection,
      ←Category.assoc,←Category.assoc,pullback.condition])


theorem field_generic_fst (K : Type) [Field K] [NumberField K] (n : ℕ) :
    fieldGeneric K n ≫ pullback.fst _ _ = pullback.fst _ _ ≫ genericEmbedding n :=
  pullback.lift_fst _ _ _

theorem field_generic_snd (K : Type) [Field K] [NumberField K] (n : ℕ) :
    fieldGeneric K n ≫ pullback.snd _ _ = pullback.snd _ _ ≫ genericProjection K :=
  pullback.lift_snd _ _ _

theorem field_generic_pullback (K : Type) [Field K] [NumberField K] (n : ℕ) :
    IsPullback (fieldGeneric K n) (pullback.snd _ _) (pullback.snd _ _) (genericProjection K) := by
  have h := (IsPullback.of_hasPullback (toSpec n) (fieldProjection K)).paste_horiz
    (genericFiber_pullback n)
  rw [←field_generic_fst,←generic_projection] at h
  exact h.of_right (field_generic_snd K n)
    (IsPullback.of_hasPullback (integralToSpec n) (integerProjection K))

def localIntegerProjection (v : FinitePrime K) :
    fieldBase (PrimeValuationRing v) ⟶ fieldBase (𝓞 K) :=
  Spec.map (CommRingCat.ofHom ((algebraMap (𝓞 K) K).codRestrict (PrimeValuationRing v) (fun a => v.valuation_le_one a)))

theorem local_integer_projection (v : FinitePrime K) :
    localGraphGeneric v ≫ localIntegerProjection v = genericProjection K := by
  rw [localGraphGeneric,localIntegerProjection,genericProjection,←Spec.map_comp]
  congr 1


def localFieldSection (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) :
    fieldBase (PrimeValuationRing v) ⟶ integralFieldGraph K n :=
  pullback.lift (localGraphSection v x hx) (localIntegerProjection v) (by
    apply Spec.preimage_injective
    exact CommRingCat.hom_ext (RingHom.ext_int _ _))

theorem local_field_section (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) :
    localGraphGeneric v ≫ localFieldSection v x hx = fieldGraphLift x hx ≫ fieldGeneric K n := by
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc,field_generic_fst,←Category.assoc (fieldGraphLift x hx),field_graph_lift,
      localFieldSection,pullback.lift_fst,localGraphSection_generic]
  · rw [Category.assoc,Category.assoc,field_generic_snd,←Category.assoc (fieldGraphLift x hx),fieldGraphLift,
      pullback.lift_snd,Category.id_comp,localFieldSection,pullback.lift_snd,local_integer_projection]


def fieldFullSupport (K : Type) [Field K] [NumberField K] (n : ℕ) : Set (fieldGraph K n) :=
  (pullback.fst (toSpec n) (fieldProjection K)) ⁻¹' (show Set (scheme n) from fullSupport n)

def fieldFullHit (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) : Prop :=
  localFieldSection v x hx (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈
    closure (fieldGeneric K n '' fieldFullSupport K n)

theorem field_hit_projection (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0)
    (h : fieldFullHit v x hx) :
    localGraphSection v x hx (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈
      closure (genericEmbedding n '' (show Set (scheme n) from fullSupport n)) := by
  let q := pullback.fst (integralToSpec n) (integerProjection K)
  have hs : closure (fieldGeneric K n '' fieldFullSupport K n) ⊆
      q ⁻¹' closure (genericEmbedding n '' (show Set (scheme n) from fullSupport n)) := by
    apply closure_minimal _ (isClosed_closure.preimage q.continuous)
    rintro _ ⟨z,hz,rfl⟩
    apply subset_closure
    exact ⟨_,hz,congrArg (fun f : fieldGraph K n ⟶ integralScheme n => f z)
      (field_generic_fst K n).symm⟩
  have he := congrArg (fun f : fieldBase (PrimeValuationRing v) ⟶ integralScheme n =>
    f (IsLocalRing.closedPoint (PrimeValuationRing v))) (show localFieldSection v x hx ≫ q =
      localGraphSection v x hx from pullback.lift_fst _ _ _)
  exact he ▸ hs h

def fieldFullCount (v₀ : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) : ℝ :=
  ∑ᶠ v : FinitePrime K, if v ≠ v₀ ∧ fieldFullHit v x hx then Real.log (primeNorm v) else 0


theorem field_count_projection (v₀ : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0)
    (hr : ∀ i, x i ≠ 0 ∧ x i ≠ 1) (hd : ∃ i j, x i ≠ x j) :
    fieldFullCount v₀ x hx ≤ fullCount v₀ x hx := by
  let T := (full_contact_finite v₀ x hx hr hd).toFinset
  have ht (v : FinitePrime K) : v ∈ T ↔ v ≠ v₀ ∧
      localGraphSection v x hx (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈
        closure (genericEmbedding n '' (show Set (scheme n) from fullSupport n)) :=
    Set.Finite.mem_toFinset _
  unfold fieldFullCount fullCount
  rw [finsum_eq_sum_of_support_subset _ (s := T) (by
    intro v hv
    by_cases h : v ≠ v₀ ∧ fieldFullHit v x hx
    · exact (ht v).mpr ⟨h.1,field_hit_projection _ _ _ h.2⟩
    · exact False.elim (hv (ite_eq_right h))),
    finsum_eq_sum_of_support_subset _ (s := T) (fun v hv =>
      (ht v).mpr (Classical.byContradiction fun h => hv (ite_eq_right h)))]
  apply Finset.sum_le_sum
  intro v hv
  rw [ite_eq_left ((ht _).mp hv)]
  split
  · exact le_rfl
  · exact Real.log_nonneg (primeNorm_one_le v)


variable [NeZero n]

theorem full_vojta_pair (hn : 2 ≤ n) :
    Vojta.ProjectivePair (toSpec n) (fullIdeal n) n where
  integral := integral hn
  proper := proper n
  projective := ⟨Index n,inferInstance,embedding n,closedImmersion n,rfl⟩
  smooth := smooth_toSpec n
  reduced := full_reduced n
  crossings := (full_crossings n).hasEtaleCrossingCharts (toSpec n)
    (by rw [full_range]; exact full_support_closed n)

theorem full_difference_canonical (hn : 2 ≤ n) :
    (atlas n).IsLogCanonical (((logWeight n).tensor diagonalWeight).bundle n).difference.frame
      (fullIdeal n) := by
  rw [funext ((((logWeight n).tensor diagonalWeight).bundle n).difference_frame)]
  exact full_log_canonical hn

theorem field_projection_heights (hn : 2 ≤ n) (x : Fin n → K) (hx : affine x ≠ 0) :
    let P := fieldGraphLift x hx ≫ pullback.fst _ _
    fieldDifferenceHeight (((logWeight n).tensor diagonalWeight).bundle n).difference P =
      graphBaseHeight x + ((n:ℝ)-1)*graphExceptionalHeight x ∧
    fieldDifferenceHeight (baseWeight.bundle n).difference P = graphBaseHeight x := by
  dsimp only
  rw [field_graph_lift,field_full_log_height hn,fieldBaseWeight_height]
  exact ⟨rfl,rfl⟩


theorem field_data_comparison {v₀ : FinitePrime K} (D : DiagonalData K n v₀)
    (hc : ∀ (x : Fin n → K) (hx : affine x ≠ 0), D.count x hx = fieldFullCount v₀ x hx)
    (A B : ℝ) (hh : ∀ (x : Fin n → K) (hx : affine x ≠ 0),
      (∀ i, x i ≠ 0 ∧ x i ≠ 1) → (∃ i j, x i ≠ x j) →
      let P := fieldGraphLift x hx ≫ pullback.fst _ _
      fieldDifferenceHeight (((logWeight n).tensor diagonalWeight).bundle n).difference P ≤
        D.logHeight x hx + A ∧
      D.baseHeight x hx ≤ fieldDifferenceHeight (baseWeight.bundle n).difference P + B) :
    D.comparison := by
  refine ⟨A,B,0,fun x hx hr hd => ?_⟩
  have he := hh x hx hr hd
  dsimp only at he
  rw [field_graph_lift] at he
  exact ⟨he.1,he.2,by rw [hc,add_zero]; exact field_count_projection v₀ x hx hr hd⟩

end SelmerRank.HigherRecord
