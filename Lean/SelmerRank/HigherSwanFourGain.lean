import SelmerRank.HigherSwanCycle

/-! Two noncommuting elements of order four give a four-element stabilizer and an anti-invariant of controlled depth. -/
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
local notation "E" => (Nat.card I * Int.toNat (coeffOrder v (2:K)))

omit [FiniteDimensional (LocalField v) L] in
theorem swan_quaternion_relation (σ ρ z : I) (hσ : σ^2 = z) (hρ : ρ^2 = z)
    (hz : z^2 = 1) (he : (σ*ρ)^2 = z) :
    ρ*σ = σ*(z*ρ) ∧ (z*ρ)*σ = σ*ρ := by
  have h : ρ*σ = σ⁻¹*z*ρ⁻¹ := by
    rw [←he,pow_two]
    group
  have h' : ρ⁻¹ = z*ρ := by
    apply inv_eq_of_mul_eq_one_left
    rw [mul_assoc,←pow_two,hρ,←pow_two,hz]
  have h₁ : ρ*σ = σ*(z*ρ) := by
    rw [h,h',mul_assoc,←hσ,pow_two,mul_assoc σ σ,←mul_assoc σ⁻¹ σ,inv_mul_cancel,one_mul]
  have hc : z*σ = σ*z := by rw [←hσ,pow_two,mul_assoc]
  refine ⟨h₁,?_⟩
  rw [mul_assoc z ρ σ,h₁,←mul_assoc z σ,hc,mul_assoc σ,←mul_assoc z z,←pow_two,hz,one_mul]

omit [FiniteDimensional (LocalField v) L] in
theorem swan_quaternion_set (ρ z : I) (hρ : ρ^2 = z) (hz : z^2 = 1) (hz' : z ≠ 1) :
    let s : Finset I := {1,z,ρ,z*ρ}
    s.card = 4 ∧ (∀ i ∈ s, i * ρ ∈ s) := by
  have h₁ : ρ ≠ 1 := fun e => hz' (by rw [←hρ,e,one_pow])
  have h₂ : ρ ≠ z := fun e => hz' (by rw [←hρ,e,hz])
  have h₃ : z*ρ ≠ 1 := by
    intro e
    exact h₂ (by
      calc
        ρ = 1*ρ := (one_mul _).symm
        _ = z*(z*ρ) := by rw [←mul_assoc,←pow_two,hz]
        _ = z := by rw [e,mul_one])
  have h₄ : z*ρ ≠ z := fun e => h₁ (mul_left_cancel (e.trans (mul_one z).symm))
  have h₅ : z*ρ ≠ ρ := fun e => hz' (mul_right_cancel (e.trans (one_mul ρ).symm))
  dsimp only
  constructor
  · rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_pair (Ne.symm h₅)]
    · simp [Ne.symm h₂,Ne.symm h₄]
    · simp [Ne.symm hz',Ne.symm h₁,Ne.symm h₃]
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢
    rcases hi with rfl | rfl | rfl | rfl
    · rw [one_mul]; exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · rw [←pow_two,hρ]; exact Or.inr (Or.inl rfl)
    · rw [mul_assoc,←pow_two,hρ,←pow_two,hz]; exact Or.inl rfl


omit [FiniteDimensional (LocalField v) L] in
theorem swan_quaternion_product (π : B) (ρ z : I) (hρ : ρ^2 = z) (hz : z^2 = 1) (hz' : z ≠ 1) :
    let s : Finset I := {1,z,ρ,z*ρ}
    let P := ∏ i ∈ s, τ i.val π
    ∀ i ∈ s, τ i.val P = P := by
  let s : Finset I := {1,z,ρ,z*ρ}
  let P := ∏ i ∈ s, τ i.val π
  have h₁ : ρ ≠ 1 := fun e => hz' (by rw [←hρ,e,one_pow])
  have h₂ : ρ ≠ z := fun e => hz' (by rw [←hρ,e,hz])
  have h₃ : z*ρ ≠ 1 := by
    intro e
    exact h₂ (by
      calc
        ρ = 1*ρ := (one_mul _).symm
        _ = z*(z*ρ) := by rw [←mul_assoc,←pow_two,hz]
        _ = z := by rw [e,mul_one])
  have h₄ : z*ρ ≠ z := fun e => h₁ (mul_left_cancel (e.trans (mul_one z).symm))
  have h₅ : z*ρ ≠ ρ := fun e => hz' (mul_right_cancel (e.trans (one_mul ρ).symm))
  have hp : τ ρ.val P = P := by
    unfold P s
    rw [Finset.prod_insert (by simp [Ne.symm hz',Ne.symm h₁,Ne.symm h₃]),
      Finset.prod_insert (by simp [Ne.symm h₂,Ne.symm h₄]),Finset.prod_pair (Ne.symm h₅)]
    simp only [map_mul,←swan_integral_mul,mul_one,show ρ*z = z*ρ by rw [←hρ,pow_two,mul_assoc],
      show ρ*ρ = z by rw [←pow_two,hρ],show ρ*(z*ρ) = 1 by
        rw [←mul_assoc,show ρ*z = z*ρ by rw [←hρ,pow_two,mul_assoc],mul_assoc,←pow_two,hρ,←pow_two,hz]]
    ac_rfl
  have ht : τ z.val P = P := by rw [←hρ,pow_two,swan_integral_mul,hp,hp]
  dsimp only
  intro i hi
  change τ i.val P = P
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · rfl
  · exact ht
  · exact hp
  · rw [swan_integral_mul,hp,ht]


omit [FiniteDimensional (LocalField v) L] in
theorem swan_quaternion_difference (π : B) (σ ρ z : I)
    (hρ : ρ^2 = z) (hz : z^2 = 1) (hz' : z ≠ 1)
    (m u : ℕ) (hu : u ≤ m) (hm : σ.val ∈ localLowerGroup v L m)
    (h₀ : ρ.val ∈ localLowerGroup v L u) (hz₀ : z.val ∈ localLowerGroup v L m) :
    let s : Finset I := {1,z,ρ,z*ρ}
    (∏ i ∈ s, (τ σ.val π - τ i.val π)) ∈ M^(s.card+2*(u+m)) := by
  have hσ' : σ.val ∈ localLowerGroup v L u := local_lower_subgroup_le v L u m hu hm
  have hz'₀ : z.val ∈ localLowerGroup v L u := local_lower_subgroup_le v L u m hu hz₀
  have h₁ : τ σ.val π - τ z.val π ∈ M^(m+1) := by
    rw [←sub_sub_sub_cancel_right _ _ π]
    exact Ideal.sub_mem _ ((local_lower_iff v L m _).mp hm π) ((local_lower_iff v L m _).mp hz₀ π)
  have h₂ (i : I) (hi : i.val ∈ localLowerGroup v L u) : τ σ.val π - τ i.val π ∈ M^(u+1) := by
    rw [←sub_sub_sub_cancel_right _ _ π]
    exact Ideal.sub_mem _ ((local_lower_iff v L u _).mp hσ' π) ((local_lower_iff v L u _).mp hi π)
  have h₃ : ρ ≠ 1 := fun e => hz' (by rw [←hρ,e,one_pow])
  have h₄ : ρ ≠ z := fun e => hz' (by rw [←hρ,e,hz])
  have h₅ : z*ρ ≠ 1 := by
    intro e
    apply h₄
    rw [←one_mul ρ,←hz,pow_two,mul_assoc,e,mul_one]
  have h₆ : z*ρ ≠ z := fun e => h₃ (mul_left_cancel (e.trans (mul_one z).symm))
  have h₇ : z*ρ ≠ ρ := fun e => hz' (mul_right_cancel (e.trans (one_mul ρ).symm))
  dsimp only
  rw [(swan_quaternion_set v L ρ z hρ hz hz').1,
    show 4+2*(u+m) = (m+1)+((m+1)+((u+1)+(u+1))) by omega,pow_add _ (m+1),pow_add _ (m+1),pow_add _ (u+1)]
  rw [Finset.prod_insert (by simp [Ne.symm hz',Ne.symm h₃,Ne.symm h₅]),
    Finset.prod_insert (by simp [Ne.symm h₄,Ne.symm h₆]),Finset.prod_pair (Ne.symm h₇)]
  exact Ideal.mul_mem_mul ((local_lower_iff v L m _).mp hm π) (Ideal.mul_mem_mul h₁
    (Ideal.mul_mem_mul (h₂ _ h₀) (h₂ (z*ρ) ((lowerSubgroup v L u).mul_mem hz'₀ h₀))))


theorem swan_quaternion_bound [Normal F L] (σ ρ z : I)
    (hσ : σ^2 = z) (hρ : ρ^2 = z) (hz : z^2 = 1) (hz' : z ≠ 1)
    (he : (σ*ρ)^2 = z) (hne : σ ∉ ({1,z,ρ,z*ρ}:Finset I))
    (m u : ℕ) (hu : u ≤ m) (hm : σ.val ∈ localLowerGroup v L m)
    (h₀ : ρ.val ∈ localLowerGroup v L u) (hz₀ : z.val ∈ localLowerGroup v L m) :
    2*(u+m) ≤ E := by
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  let s : Finset I := {1,z,ρ,z*ρ}
  let P := ∏ i ∈ s, τ i.val π
  have hs : s.card = 4 := (swan_quaternion_set v L ρ z hρ hz hz').1
  have hp : ∀ i ∈ s, τ i.val P = P := swan_quaternion_product v L π ρ z hρ hz hz'
  obtain ⟨hP,hspan⟩ := swan_fixed_span v L π hπ hJ s
  let x := τ σ.val P - P
  have hx : x ≠ 0 := sub_ne_zero.mpr (swan_fixed_product v L π hπ hJ s (by omega)
    P hspan hp σ hne)
  have ha : τ σ.val x = -x := by
    dsimp only [x]
    rw [map_sub,←swan_integral_mul,←pow_two,hσ,hp z (by simp [s]),neg_sub]
  have hf : ∀ i ∈ s, τ i.val x = x := by
    intro i hi
    have h : ∃ j ∈ s, i*σ = σ*j := by
      obtain ⟨h₁,h₂⟩ := swan_quaternion_relation v L σ ρ z hσ hρ hz he
      simp only [s,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with hi | hi | hi | hi <;> subst i
      · exact ⟨1,by simp [s],by rw [one_mul,mul_one]⟩
      · exact ⟨z,by simp [s],by rw [←hσ,pow_two,mul_assoc]⟩
      · exact ⟨z*ρ,by simp [s],h₁⟩
      · exact ⟨ρ,by simp [s],h₂⟩
    obtain ⟨j,hj,he'⟩ := h
    dsimp only [x]
    rw [map_sub,←swan_integral_mul,he',swan_integral_mul,hp j hj,hp i hi]
  have hd := swan_quaternion_difference v L π σ ρ z hρ hz hz' m u hu hm h₀ hz₀
  exact swan_anti_bound v L σ x hx ha _ fun r hr =>
    swan_fixed_gain v L π hπ hJ s (by omega) P hP hspan hp σ _ hd r x hr hf

end SelmerRank.HigherRecord
