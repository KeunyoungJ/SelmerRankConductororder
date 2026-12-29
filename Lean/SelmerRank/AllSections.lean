import SelmerRank.ManuscriptVojta
import SelmerRank.HigherFullModel

/-! The fixed-field specialization of the closed-point bound gives the
original S hypothesis on every section, including sections outside the
affine tuple charts. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- Project a local section to the integral model over the integers.
Conversely lift an integral point along the local base map. -/
theorem section_model_hit (v : FinitePrime K) (P : fieldBase K ⟶ fieldGraph K n)
    (hP : P ≫ pullback.snd _ _ = 𝟙 _) :
    sectionBoundaryHit v P ↔ fieldModelHit (fullVojtaModel n) (P ≫ pullback.fst _ _) v := by
  let q := pullback.fst (integralToSpec n) (integerProjection K)
  change _ ↔ (∃ s : fieldBase (PrimeValuationRing v) ⟶ integralScheme n,
    localGraphGeneric v ≫ s = (P ≫ pullback.fst _ _) ≫ genericEmbedding n ∧
    s (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈
      closure (genericEmbedding n '' Set.range (fullIdeal n).subschemeι))
  rw [full_range, sectionBoundaryHit, field_full_closure]
  constructor
  · rintro ⟨s, _, hs, hm⟩
    refine ⟨s ≫ q, ?_, hm⟩
    rw [← Category.assoc, hs, Category.assoc, field_generic_fst, Category.assoc]
  · rintro ⟨s, hs, hm⟩
    have hbase : s ≫ integralToSpec n = localIntegerProjection v ≫ integerProjection K := by
      apply Spec.preimage_injective
      exact CommRingCat.hom_ext (RingHom.ext_int _ _)
    let t := pullback.lift s (localIntegerProjection v) hbase
    refine ⟨t, pullback.lift_snd _ _ _, ?_, ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hs, Category.assoc, Category.assoc P (fieldGeneric K n),
          field_generic_fst]
      · rw [Category.assoc, pullback.lift_snd, local_integer_projection, Category.assoc P (fieldGeneric K n),
          field_generic_snd, ← Category.assoc, hP, Category.id_comp]
    · change (t ≫ q) (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈
        closure (genericEmbedding n '' (show Set (scheme n) from fullSupport n))
      rw [show t ≫ q = s from pullback.lift_fst _ _ _]
      exact hm

/-- Both sums are supported on the finite contact set. Dropping the fixed
prime costs at most one logarithmic norm, independently of the section. -/
theorem section_count_bound (v₀ : FinitePrime K) (P : fieldBase K ⟶ fieldGraph K n)
    (hP : P ≫ pullback.snd _ _ = 𝟙 _)
    (ho : P (IsLocalRing.closedPoint K) ∉ fieldFullSupport K n) :
    fieldModelCount (fullVojtaModel n) (P ≫ pullback.fst _ _) ≤
      sectionTruncatedCount v₀ P + Real.log (primeNorm v₀) := by
  let Q := P ≫ pullback.fst (toSpec n) (fieldProjection K)
  have hQ : Q (IsLocalRing.closedPoint K) ∉ Set.range (fullIdeal n).subschemeι := by
    rw [full_range]
    exact ho
  let T := (contactFinite_proved (fullVojtaModel n) Q hQ).toFinset
  have ht (v : FinitePrime K) : v ∈ T ↔ fieldModelHit (fullVojtaModel n) Q v :=
    Set.Finite.mem_toFinset _
  let f := fun v => if fieldModelHit (fullVojtaModel n) Q v then Real.log (primeNorm v) else 0
  let g := fun v => if v ≠ v₀ ∧ sectionBoundaryHit v P then Real.log (primeNorm v) else 0
  have h₁ : Function.support f ⊆ (T : Set (FinitePrime K)) := by
    intro v hv
    exact (ht v).mpr (Classical.byContradiction fun h => hv (ite_eq_right h))
  have h₂ : Function.support g ⊆ (T : Set (FinitePrime K)) := by
    intro v hv
    have h : v ≠ v₀ ∧ sectionBoundaryHit v P := Classical.byContradiction fun h => hv (ite_eq_right h)
    exact (ht v).mpr ((section_model_hit v P hP).mp h.2)
  change ∑ᶠ v, f v ≤ (∑ᶠ v, g v) + _
  rw [finsum_eq_sum_of_support_subset f h₁, finsum_eq_sum_of_support_subset g h₂]
  have h : ∀ v, v ≠ v₀ → f v = g v := by
    intro v hv
    simp [f, g, Q, hv, section_model_hit v P hP]
  by_cases hv : v₀ ∈ T
  · rw [← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase T g hv,
      Finset.sum_congr rfl (fun v hmem => h v (Finset.mem_erase.mp hmem).1)]
    simp only [g, ne_eq, not_true_eq_false, false_and, ite_false, zero_add]
    rw [add_comm]
    apply add_le_add_right
    unfold f
    split
    · exact le_rfl
    · exact Real.log_nonneg (primeNorm_gt_one v₀).le
  · rw [Finset.sum_congr rfl (fun v hmem => h v (fun he => hv (he ▸ hmem)))]
    exact le_add_of_nonneg_right (Real.log_nonneg (primeNorm_gt_one v₀).le)

/-- The proper exceptional set pulls back along the surjective base change
projection. The omitted prime contributes only to the additive constant. -/
theorem manuscript_vojta_of_absolute (h : AbsolutePointHeightBound K) : ManuscriptVojta K := by
  let v₀ : FinitePrime K := Classical.choice finitePrime_nonempty
  have hA : OpenAITheoremAForFixedExtension K :=
    fixedExtension_of_supportBound (support_bound_of_absolute h)
  refine ⟨v₀, fun n _ hn τ hτ => ?_⟩
  have hn' : 2 ≤ n := by omega
  obtain ⟨Z, C, hz, hp, _, he⟩ := hA (toSpec n) (fullIdeal n) n (full_vojta_pair hn')
    (fullVojtaModel n) (atlas n) _ _ (full_difference_canonical hn') (base_difference_big n) τ hτ
  let q := pullback.fst (toSpec n) (fieldProjection K)
  have hq : Function.Surjective q := by
    let : Surjective (fieldProjection K) := ⟨fun x => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
    let : Surjective q := inferInstanceAs (Surjective (pullback.fst (toSpec n) (fieldProjection K)))
    exact q.surjective
  refine ⟨q ⁻¹' Z, C + Real.log (primeNorm v₀), hz.preimage q.continuous,
    fun ht => hp (Set.eq_univ_of_forall fun x => ?_), fun P hP hZ ho => ?_⟩
  · obtain ⟨y, rfl⟩ := hq x
    exact show y ∈ q ⁻¹' Z from ht.symm ▸ Set.mem_univ _
  · have hw : P ≫ q ≫ toSpec n = fieldProjection K := by
      rw [pullback.condition, ← Category.assoc, hP, Category.id_comp]
    have hi := he (P ≫ q) (by rw [Category.assoc]; exact hw) hZ
    unfold sectionHeight
    linarith only [hi, section_count_bound v₀ P hP ho]

end SelmerRank.HigherRecord
