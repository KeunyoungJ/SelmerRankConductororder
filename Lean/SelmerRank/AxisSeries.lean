import SelmerRank.PrimeSeries
import SelmerRank.AxisClasses
import SelmerRank.ConductorTransfer

set_option autoImplicit false
noncomputable section
open Filter Asymptotics IsDedekindDomain
open scoped NumberField Classical

namespace SelmerRank

/-- Summation over fibers, using only bounds on finite subsets. -/
theorem summable_of_fiber_sum_le {ι κ : Type} (key : ι → κ) (f : ι → ℝ)
    (g : κ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ k, 0 ≤ g k)
    (hs : Summable g)
    (hb : ∀ k : κ, ∀ T : Finset ι, (∀ i ∈ T, key i = k) → ∑ i ∈ T, f i ≤ g k) :
    Summable f := by
  apply summable_of_sum_le hf (c := ∑' k, g k)
  intro T
  rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem key hi)]
  exact (Finset.sum_le_sum (fun k _ => hb k _ (fun i hi => (Finset.mem_filter.mp hi).2))).trans
    (hs.sum_le_tsum _ (fun k _ => hg k))

theorem real_rpow_prod {ι : Type} (S : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ S, 0 ≤ f i)
    (r : ℝ) : (∏ i ∈ S, f i)^r = ∏ i ∈ S, f i ^ r := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (h i (Finset.mem_insert_self _ _))
        (Finset.prod_nonneg fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]

variable {K : Type} [Field K] [NumberField K]

theorem WildExponents.additiveProduct_le_norm (W : WildExponents K) (E : IsoClass K) :
    (∏ v ∈ tameAdditiveSet E, primeNorm v ^ 2) ≤ (W.candidateNorm E : ℝ) := by
  have he (v : FinitePrime K) (hv : v ∈ tameAdditiveSet E) : W.exponent E v = 2 := by
    obtain ⟨ht,hm⟩ := (mem_tameAdditiveSet _ _).mp hv
    simp [WildExponents.exponent, ht, tameFormula, hm]
  rw [W.candidateNorm_prod E _ (Finset.Subset.refl _)]
  calc
    _ = ∏ v ∈ tameAdditiveSet E, primeNorm v ^ W.exponent E v :=
      Finset.prod_congr rfl (fun v hv => by rw [he v hv])
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀
      (fun v hv => (W.mem_support E v).mpr (by rw [he v hv]; decide))
      (fun v _ => by unfold primeNorm; positivity)
      (fun v _ _ => one_le_pow₀ (primeNorm_one_le v))

/-- A uniform bound for the number of curves on one axis with fixed tame
additive support. All wild primes are included in the allowed support. -/
theorem axis_fixed_support_count (hfin : PowerSelmerFiniteness K) (b : Bool)
    (T : Finset (IsoClass K)) (S : Finset (FinitePrime K))
    (hT : ∀ E ∈ T, OnAxis b E ∧ tameAdditiveSet E = S) :
    ∃ C : ℕ, C = Nat.card (selmerGroup (K := K) (S := (∅ : Set (FinitePrime K)))
        (n := axisPower b)) * (axisPower b)^(wildPlaces K).card ∧
      T.card ≤ C * (axisPower b)^S.card := by
  refine ⟨_,rfl,?_⟩
  have h := axis_fiber_card_le hfin b T (S ∪ wildPlaces K)
    (fun E hE => (hT E hE).1)
    (fun E hE => by rw [(hT E hE).2])
  refine h.trans ?_
  rw [mul_assoc, ← pow_add, add_comm (wildPlaces K).card]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (axisPower_pos b) (Finset.card_union_le _ _))

namespace WildExponents

variable (W : WildExponents K) (negative : IsoClass K → Bool)

theorem axis_single_series (hfin : PowerSelmerFiniteness K) (b : Bool)
    {t : ℝ} (ht : 1/2 < t) :
    Summable (fun E : IsoClass K => if OnAxis b E then
      1 / (W.candidateNorm E : ℝ)^t else 0) := by
  let n := axisPower b
  let C : ℕ := Nat.card (selmerGroup (K := K) (S := (∅ : Set (FinitePrime K)))
        (n := n)) * n^(wildPlaces K).card
  let f (E : IsoClass K) := if OnAxis b E then 1 / (W.candidateNorm E : ℝ)^t else 0
  let g (S : Finset (FinitePrime K)) := (C : ℝ) * ∏ v ∈ S, (n : ℝ) / primeNorm v ^ (2*t)
  have hg (S : Finset (FinitePrime K)) : 0 ≤ g S := by
    unfold g
    apply mul_nonneg (by positivity)
    apply Finset.prod_nonneg
    intro v _
    exact div_nonneg (by positivity) (Real.rpow_nonneg (zero_le_one.trans (primeNorm_one_le v)) _)
  have hs : Summable g := (primeSubset_series (by linarith : 1 < 2*t)
    (show (0:ℝ) ≤ n by positivity)).mul_left _
  apply summable_of_fiber_sum_le tameAdditiveSet f g
    (fun E => by unfold f; split <;> positivity) hg hs
  intro S T hT
  let U := T.filter (OnAxis b)
  have hsum : ∑ E ∈ T, f E = ∑ E ∈ U, 1 / (W.candidateNorm E : ℝ)^t := by
    simp [U,f,Finset.sum_filter]
  rw [hsum]
  have hU (E : IsoClass K) (hE : E ∈ U) :
      OnAxis b E ∧ tameAdditiveSet E = S :=
    ⟨(Finset.mem_filter.mp hE).2,hT E (Finset.mem_filter.mp hE).1⟩
  obtain ⟨C',hC',hcard⟩ := axis_fixed_support_count hfin b U S hU
  have hc : C' = C := hC'
  rw [hc] at hcard
  have hn (v : FinitePrime K) : 0 < primeNorm v := zero_lt_one.trans_le (primeNorm_one_le v)
  have hprod : 0 < ∏ v ∈ S, primeNorm v ^ (2*t) :=
    Finset.prod_pos fun v _ => Real.rpow_pos_of_pos (hn v) _
  calc
    _ ≤ ∑ _E ∈ U, 1 / ∏ v ∈ S, primeNorm v ^ (2*t) := by
      apply Finset.sum_le_sum
      intro E hE
      have hle := W.additiveProduct_le_norm E
      rw [(hU E hE).2] at hle
      apply one_div_le_one_div_of_le hprod
      calc
        _ = (∏ v ∈ S, primeNorm v ^ 2)^t := by
          rw [real_rpow_prod _ _ (fun v _ => pow_nonneg (hn v).le _) t]
          exact Finset.prod_congr rfl (fun v _ => by
            rw [← Real.rpow_natCast_mul (hn v).le]; norm_num)
        _ ≤ _ := Real.rpow_le_rpow (Finset.prod_nonneg fun v _ => pow_nonneg (hn v).le _) hle
          (by linarith)
    _ = (U.card : ℝ) * (1 / ∏ v ∈ S, primeNorm v ^ (2*t)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((C : ℝ) * (n : ℝ)^S.card) * (1 / ∏ v ∈ S, primeNorm v ^ (2*t)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = g S := by
      simp only [g, Finset.prod_div_distrib, Finset.prod_const]
      ring

theorem axisMoment_summable (hfin : PowerSelmerFiniteness K)
    {t : ℝ} (ht : 1/2 < t) : Summable (axisMoment (W.family negative) t) := by
  apply ((W.axis_single_series hfin true ht).add (W.axis_single_series hfin false ht)).congr
  intro E
  have hp := axis_partition E
  have hd := axis_disjoint E
  by_cases h₁ : OnAxis true E <;> by_cases h₂ : OnAxis false E
  · exact (hd ⟨h₁,h₂⟩).elim
  · have h := hp.mpr (Or.inl h₁)
    simp [h₁,h₂,axisMoment,h,WildExponents.family,selmerPointFamily]
  · have h := hp.mpr (Or.inr h₂)
    simp [h₁,h₂,axisMoment,h,WildExponents.family,selmerPointFamily]
  · have h : ¬ regularClass E = false := fun h => (hp.mp h).elim h₁ h₂
    simp [h₁,h₂,axisMoment,h]

theorem finiteCutoffs_of_regular_series (hfin : PowerSelmerFiniteness K)
    {s : ℝ} (hs : 1 < s)
    (hM : Summable (heightMoment (W.family negative) correctedHeight s)) :
    FiniteCutoffs (W.family negative) :=
  W.finiteCutoffs_of_two_series negative hs zero_lt_one hM
    (W.axisMoment_summable negative hfin (by norm_num : 1/2 < (1:ℝ)))

theorem meanGoal_of_regular_series_and_central (hfin : PowerSelmerFiniteness K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (hG : GeometricMultiplicationInput K)
    (hgood : ∀ E v, W.exponent E v = 0 → GoodAt v (shortCurve E.out))
    (hdiv : GoodDivisionFibers K) (hI : LocalInertiaCriterion K)
    {γ ε c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hγ : 0 < γ) (hγ' : γ < 1/4)
    (he : 0 < ε) (he' : ε < γ/24)
    (hM : Summable (heightMoment (W.family negative) correctedHeight (1+ε)))
    (hcentral : ∀ h : FiniteCutoffs (W.family negative), ∀ m : ℕ, 1 ≤ m → m ≤ 5 →
      CountEstimate (fun X => ∑ E ∈ centralSample (W.family negative) h correctedHeight X (X^(1+γ)),
        selmerSize (W.family negative) m E) c δ (meanCoefficient m)) :
    MeanGoal (W.family negative) :=
  W.meanGoal_of_local_and_central negative C hf hG hgood hdiv hI hc hδ hγ hγ'
    he he' hM (W.axisMoment_summable negative hfin (by linarith)) hcentral

end WildExponents
end SelmerRank
