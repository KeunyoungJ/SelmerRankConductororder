import SelmerRank.HigherBadPowers
import SelmerRank.HigherRecordPairTail
import SelmerRank.TorsionExceptionSaving

/-! Small bad ideals allow the count to be made over the invariant
pair. Include the exceptions from the raw shell and invert the fixed
scaling used in the large square-record estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HomogeneousDiscriminant QuarticPoint

variable {K : Type} [Field K] [NumberField K] {n e k c : ℕ} {b ε s β η : ℝ}
    {D : HomogeneousDiscriminant n e} (I : IntegralInvariantDiscriminant D)
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (a : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K))

theorem torsion_pairs_four :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X Z : ℝ, 1 ≤ Z → ∃ t : Finset (Pair K),
      (t.card:ℝ) ≤ M*Z^(1/2:ℝ) ∧
      ∀ p ∈ pairs hC a X Z, rationalTorsionException 4 (pairClass p) → p ∈ t := by
  obtain ⟨M,hM,h⟩ := rawCubicRootSample_bound (chosenContent a)
  refine ⟨M*2^(1/2:ℝ),by positivity,fun X Z hZ => ⟨rawCubicRootSample (chosenContent a) (2*Z),?_,?_⟩⟩
  · rw [mul_assoc,←Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith)]
    exact h _ (by linarith)
  intro p hp ht
  obtain ⟨P,hP,h₂⟩ := rationalFourTorsion_two _ ht
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1,
    (classCubicRoot_pair p).mp (rationalTwoTorsion_has_root _ P hP h₂)⟩

theorem torsion_pairs_five :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X Z : ℝ, 1 ≤ Z → ∃ t : Finset (Pair K),
      (t.card:ℝ) ≤ M*Z^(1/2:ℝ) ∧
      ∀ p ∈ pairs hC a X Z, rationalTorsionException 5 (pairClass p) → p ∈ t := by
  obtain ⟨M,hM,h⟩ := rawOddRootSample_bound 5 (chosenContent a)
  refine ⟨M*2^(1/2:ℝ),by positivity,fun X Z hZ => ⟨rawOddRootSample 5 (chosenContent a) (2*Z),?_,?_⟩⟩
  · rw [mul_assoc,←Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith)]
    exact h _ (by linarith)
  intro p hp ht
  obtain ⟨P,hP,h₅⟩ := ht
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1,
    (classOddRoot_pair 5 p).mp (rationalOddTorsion_classRoot 5 (Or.inr rfl) _ P hP h₅)⟩

omit [NumberField K] in
theorem twistPair_inv (w : Kˣ) (p : Pair K) : twistPair w⁻¹ (twistPair w p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · change ((↑w⁻¹:K)^2)*((w:K)^2*p.val.1) = _
    rw [Units.val_inv_eq_inv_val,←mul_assoc,←mul_pow,inv_mul_cancel₀ w.ne_zero,one_pow,one_mul]
  · change ((↑w⁻¹:K)^3)*((w:K)^3*p.val.2) = _
    rw [Units.val_inv_eq_inv_val,←mul_assoc,←mul_pow,inv_mul_cancel₀ w.ne_zero,one_pow,one_mul]


theorem bad_pairs (h6 : ∀ v : FinitePrime K, v ∉ D.exceptionalPlaces K → (6:𝓞 K) ∉ v.asIdeal)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hst : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hS : wildPlaces K ∪ contentSupport (chosenContent a) ⊆ S)
    (m : ℕ) (hT : ∃ M : ℝ, 0 ≤ M ∧ ∀ X Z : ℝ, 1 ≤ Z → ∃ t : Finset (Pair K),
      (t.card:ℝ) ≤ M*Z^(1/2:ℝ) ∧
      ∀ p ∈ pairs hC a X Z, rationalTorsionException m (pairClass p) → p ∈ t)
    (w : Kˣ) (h : BadPowers (n+1) e (Module.finrank ℚ K) k c b ε s β η) :
    ∃ B M Z₀ : ℝ, 0 < B ∧ 0 ≤ M ∧ 2 ≤ Z₀ ∧ ∀ X Z : ℝ, Z₀ ≤ Z →
      ∃ t : Finset (Pair K), (t.card:ℝ) ≤ M*Z^(5/6-b/104) ∧
      ∀ (p : Pair K) (z : Fin (n+1) → 𝓞 K) (hz : D.eval z ≠ 0),
        I.pairOfVector z hz = twistPair w p → quarticShellSlice (chosenContent a) Z (archPairOf p) →
        orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K (D.eval z))) ≤ B*Z ∧
          (((D.badIdeal z).val.absNorm:ℝ) ≤ Z^β →
            (Z^b < ((D.squareDiscIdeal z).absNorm:ℝ) ∨
              p ∈ tested hC U a X Z ∧ (rationalTorsionException m (pairClass p) ∨
                p ∈ omitted hC m U a S b X Z)) → p ∈ t) := by
  obtain ⟨B,l,r,hB,hl,hbounds⟩ := cleared_bounds I w (chosenContent a)
  obtain ⟨M,Z₀,hM,h₀,hs⟩ := small_pair_count D I h6 hBW hA hC hst hP
    (fun _ => false) (actualFiniteCutoffs hA hC _) b β B l r h.small h.cutoff.le h.upper hB hl
  obtain ⟨R,hR,ho⟩ := omitted_count hC m U a S b hA hS h.window.positive
  obtain ⟨T,hT',ht⟩ := hT
  let α := 5/6-b/104
  refine ⟨B,M+R*2^α+T,Z₀,hB,by positivity,h₀,fun X Z hZ => ?_⟩
  have hz : 1 ≤ Z := by linarith
  have hz' := zero_lt_one.trans_le hz
  obtain ⟨t,ht₁,ht₂⟩ := ht X Z hz
  obtain ⟨q,hq,_,hq'⟩ := hs Z hZ _ (Real.rpow_pos_of_pos hz' _)
  let u := q.image (twistPair w⁻¹)
  let v := omitted hC m U a S b X Z
  refine ⟨u ∪ v ∪ t,?_,fun p z hn hp hp' => ?_⟩
  · have hu : (u.card:ℝ) ≤ M*Z^α := by
      refine (Nat.cast_le.mpr Finset.card_image_le).trans (hq.trans ?_)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz (by
        unfold α
        linarith [h.upper,h.window.positive])) hM
    have hv : (v.card:ℝ) ≤ R*2^α*Z^α := by
      rw [mul_assoc,←Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hz'.le]
      exact ho X Z hz
    have ht₃ := ht₁.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hz (show (1:ℝ)/2 ≤ α by unfold α; linarith [h.small])) hT')
    have hc : ((u ∪ v ∪ t).card:ℝ) ≤ (u.card:ℝ)+v.card+t.card := by
      exact_mod_cast (Finset.card_union_le (u ∪ v) t).trans
        (Nat.add_le_add_right (Finset.card_union_le u v) _)
    rw [add_mul,add_mul]
    exact hc.trans (add_le_add (add_le_add hu hv) ht₃)
  obtain ⟨hd,harch⟩ := hbounds Z hz' p z hn hp hp'
  refine ⟨hd,fun hb he => ?_⟩
  rcases he with he|⟨hy,he|he⟩
  · have hq₀ := hq' z hn hb he hd harch
    rw [hp] at hq₀
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨_,hq₀,twistPair_inv w p⟩))
  · exact Finset.mem_union_right _ (ht₂ _ (Finset.mem_filter.mp hy).1 he)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ he)

end SelmerRank.HigherRecord
