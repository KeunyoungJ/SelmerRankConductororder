import SelmerRank.HigherSwanThreeRoot

/-! Lower bounds for the difference of an integral element and its conjugate, using an extra fixed conjugate of the uniformizer when present. -/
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

theorem swan_gap_factor (π : B) (hπ : π ≠ 0) (hJ : M = Ideal.span {π})
    (σ : I) (m : ℕ) (hm : σ.val ∈ localLowerGroup v L m) (x : B) :
    τ σ.val x - x ∈ M^(m+1) ∧
      (∀ ρ : I, ρ ≠ 1 → τ ρ.val x = x → τ σ.val x - x ∈ M^(m+2)) := by
  have hs := (swan_uniformizer_test v L π hJ _ σ.property m).mp hm
  refine ⟨(local_lower_iff v L m _).mp hm x,?_⟩
  intro ρ hn hf
  obtain ⟨P,hP⟩ := swan_interpolate v L π hπ hJ x
  obtain ⟨Q,hQ⟩ := (X_sub_C_dvd_sub_C_eval : X - C π ∣ P - C (P.eval π))
  have e : P.eval π = x := hP 1
  have h : Q.eval (τ ρ.val π) = 0 := by
    have ht := congrArg (eval (τ ρ.val π)) hQ
    rw [eval_sub,eval_C,hP,e,hf,sub_self,eval_mul,eval_sub,eval_X,eval_C] at ht
    have he : τ ρ.val π - π ≠ 0 := fun eq => hn
      (swan_uniformizer_injective v L π hJ (sub_eq_zero.mp eq))
    exact (mul_eq_zero.mp ht.symm).resolve_left he
  have hq : Q.eval (τ σ.val π) ∈ M := by
    have he : τ σ.val π - τ ρ.val π ∈ M := by
      have ha := (local_lower_iff v L 0 _).mp σ.property π
      have hb := (local_lower_iff v L 0 _).mp ρ.property π
      rw [pow_one] at ha hb
      exact sub_sub_sub_cancel_right _ _ π ▸ Ideal.sub_mem _ ha hb
    have h' := sub_dvd_eval_sub (τ σ.val π) (τ ρ.val π) Q
    rw [h,sub_zero] at h'
    obtain ⟨b,hb⟩ := h'
    rw [hb]
    exact Ideal.mul_mem_right _ _ he
  have he := congrArg (eval (τ σ.val π)) hQ
  rw [eval_sub,eval_C,hP,e,eval_mul,eval_sub,eval_X,eval_C] at he
  rw [he,pow_succ]
  exact Ideal.mul_mem_mul hs hq


theorem swan_three_gap (σ ρ : I) (m : ℕ) (hm : σ.val ∈ localLowerGroup v L m)
    (x : B) (hf : τ ρ.val x = x)
    (hc : Nat.card I = 3 ∨ Nat.card I = 6 ∧ ρ ≠ 1) :
    τ σ.val x - x ∈ M^(m+(Nat.card I)/3) := by
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  obtain ⟨h₁,h₂⟩ := swan_gap_factor v L π hπ hJ σ m hm x
  rcases hc with h | ⟨h,hn⟩
  · rw [h]
    exact h₁
  · rw [h]
    exact h₂ ρ hn hf

end SelmerRank.HigherRecord
