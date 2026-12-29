import SelmerRank.HigherSwanDyadicOgg

/-! A gain in depth for elements fixed by a set of conjugations. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve IsLocalRing Polynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : IntermediateField (LocalField v) (AlgebraicClosure (LocalField v)))
    [FiniteDimensional (LocalField v) L]
local notation "B" => localExtensionIntegers v L
local notation "I" => lowerSubgroup v L 0
local notation "M" => Ideal.jacobson (⊥ : Ideal (localExtensionIntegers v L))
local notation "τ" => localIntegralMap v L
local notation "F" => LocalField v

omit [FiniteDimensional (LocalField v) L] in
theorem swan_nodal_dvd {A ι : Type} [CommRing A] [IsDomain A] (t : ι → A)
    (ht : Function.Injective t) (s : Finset ι) (P : A[X])
    (h : ∀ i ∈ s, P.eval (t i) = 0) : (∏ i ∈ s, (X-C (t i))) ∣ P := by
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show P.IsRoot (t i) from h i (Finset.mem_insert_self _ _))
    have h' (j : ι) (hj : j ∈ s) : Q.eval (t j) = 0 := by
      have he := h j (Finset.mem_insert_of_mem hj)
      rw [hQ,eval_mul,eval_sub,eval_X,eval_C] at he
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (ht.ne (fun e => hi (e ▸ hj))))
    rw [Finset.prod_insert hi,hQ]
    exact mul_dvd_mul_left _ (ih Q h')

theorem swan_fixed_eval (π : B) (hπ : π ≠ 0) (hJ : M = Ideal.span {π})
    (s : Finset I) (y : B) (hy : ∀ i ∈ s, τ i.val y = y) (σ : I)
    (d : ℕ) (hd : (∏ i ∈ s, (τ σ.val π - τ i.val π)) ∈ M^(s.card+d)) :
    τ σ.val y - y ∈ M^(s.card+d) := by
  obtain ⟨P,hP⟩ := swan_interpolate v L π hπ hJ y
  have h := swan_nodal_dvd _ (swan_uniformizer_injective v L π hJ) s (P-C y) (by
    intro i hi
    rw [eval_sub,hP,eval_C,hy i hi,sub_self])
  have he := eval_dvd (x:=τ σ.val π) h
  rw [eval_sub,hP,eval_C,eval_prod] at he
  simp only [eval_sub,eval_X,eval_C] at he
  obtain ⟨b,hb⟩ := he
  rw [hb]
  exact Ideal.mul_mem_right _ _ hd


theorem swan_fixed_gain (π : B) (hπ : π ≠ 0) (hJ : M = Ideal.span {π})
    (s : Finset I) (hs : 0 < s.card) (P : B) (hp : P ≠ 0)
    (hspan : Ideal.span {P} = M^s.card) (hP : ∀ i ∈ s, τ i.val P = P) (σ : I)
    (d : ℕ) (hd : (∏ i ∈ s, (τ σ.val π - τ i.val π)) ∈ M^(s.card+d))
    (r : ℕ) (y : B) (hy : y ∈ M^r) (hy' : ∀ i ∈ s, τ i.val y = y) :
    τ σ.val y - y ∈ M^(r+d) := by
  induction r using Nat.strong_induction_on generalizing y with
  | h r ih =>
    by_cases he : r ≤ s.card
    · exact Ideal.pow_le_pow_right (Nat.add_le_add_right he d)
        (swan_fixed_eval v L π hπ hJ s y hy' σ d hd)
    let a := r-s.card
    have hr : r = s.card+a := by unfold a; omega
    rw [hr,pow_add,←hspan,Ideal.mem_span_singleton_mul] at hy
    obtain ⟨b,hb,rfl⟩ := hy
    have hf : ∀ i ∈ s, τ i.val b = b := by
      intro i hi
      apply mul_left_cancel₀ hp
      rw [←hP i hi,←map_mul,hy' i hi,hP i hi]
    have h₁ := ih a (by omega) b hb hf
    have h₂ := swan_fixed_eval v L π hπ hJ s P hP σ d hd
    have h₃ : τ σ.val P ∈ M^s.card :=
      (swan_depth_action v L σ _ _).mpr (by rw [←hspan]; exact Ideal.subset_span (Set.mem_singleton _))
    rw [map_mul,show τ σ.val P * τ σ.val b - P*b =
      τ σ.val P * (τ σ.val b - b) + (τ σ.val P - P)*b by ring]
    apply Ideal.add_mem
    · rw [hr,add_assoc,pow_add]
      exact Ideal.mul_mem_mul h₃ h₁
    · rw [hr,add_right_comm,pow_add]
      exact Ideal.mul_mem_mul h₂ hb


theorem swan_fixed_product (π : B) (hπ : π ≠ 0) (hJ : M = Ideal.span {π})
    (s : Finset I) (hs : 0 < s.card) (P : B) (hspan : Ideal.span {P} = M^s.card)
    (hP : ∀ i ∈ s, τ i.val P = P) (σ : I) (hσ : σ ∉ s) : τ σ.val P ≠ P := by
  intro he
  have hp : P ∈ M^s.card := hspan ▸ Ideal.subset_span (Set.mem_singleton _)
  have h₀ : P ∈ M := by simpa using (Ideal.pow_le_pow_right hs hp : P ∈ M^1)
  rw [hJ,Ideal.mem_span_singleton] at h₀
  obtain ⟨b,hb⟩ := h₀
  obtain ⟨Q,hQ⟩ := swan_interpolate v L π hπ hJ b
  have h := swan_nodal_dvd _ (swan_uniformizer_injective v L π hJ) (insert σ s) (X*Q-C P) (by
    intro i hi
    rw [eval_sub,eval_C,eval_mul,eval_X,hQ,←map_mul,←hb]
    rcases Finset.mem_insert.mp hi with e | e
    · rw [e,he,sub_self]
    · rw [hP i e,sub_self])
  have h₁ := eval_dvd (x:=0) h
  rw [eval_prod,eval_sub,eval_C,eval_mul,eval_X,zero_mul] at h₁
  simp only [eval_sub,eval_X,eval_C] at h₁
  have h₂ (S : Finset I) : (∏ i ∈ S, (0-τ i.val π)) ∈ M^S.card := by
    induction S using Finset.induction_on
    · simp
    · rename_i i t hi ih
      rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ,mul_comm (0-τ i.val π)]
      exact Ideal.mul_mem_mul ih (by
        rw [zero_sub]
        apply (M).neg_mem
        exact (swan_integral_mem v L i π).mpr (by rw [hJ]; exact Ideal.subset_span (Set.mem_singleton _)))
  obtain ⟨w,hw⟩ := h₁
  have h₃ : P ∈ M^(s.card+1) := by
    rw [←neg_neg P]
    apply (M^(s.card+1)).neg_mem
    rw [←zero_sub,hw,←Finset.card_insert_of_notMem hσ]
    exact Ideal.mul_mem_right _ _ (h₂ _)
  have h₄ : M^s.card ≤ M^(s.card+1) := by
    rw [←hspan]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h₃)
  have h₅ : π^s.card ∈ M^s.card := by rw [hJ,Ideal.span_singleton_pow]; exact Ideal.subset_span (Set.mem_singleton _)
  exact lower_power_nonzero M π hπ hJ s.card 1
    (by
      let : IsDiscreteValuationRing B := swan_dvr v L
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
      exact fun h => (mem_maximalIdeal _ |>.mp h) isUnit_one) (by rw [mul_one]; exact h₄ h₅)


omit [FiniteDimensional (LocalField v) L] in
theorem swan_fixed_span (π : B) (hπ : π ≠ 0) (hJ : M = Ideal.span {π})
    (s : Finset I) :
    (∏ i ∈ s, τ i.val π) ≠ 0 ∧ Ideal.span {∏ i ∈ s, τ i.val π} = M^s.card := by
  constructor
  · exact Finset.prod_ne_zero_iff.mpr fun i _ e =>
      hπ (swan_integral_injective v L i (e.trans (map_zero _).symm))
  · have h (i : I) : Ideal.span {τ i.val π} = M := by
      obtain ⟨a,ha⟩ := swan_integral_uniformizer v L π hπ hJ i
      rw [ha,hJ]
      exact Ideal.span_singleton_eq_span_singleton.mpr (Associated.symm ⟨a,rfl⟩)
    rw [←Ideal.prod_span_singleton,Finset.prod_congr rfl (fun i _ => h i),Finset.prod_const]

end SelmerRank.HigherRecord
