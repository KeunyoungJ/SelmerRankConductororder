import SelmerRank.LocalSwan
import Mathlib.RingTheory.Filtration

/-! A finite-order automorphism trivial modulo the square of the Jacobson
radical has trivial prime-to-residue-characteristic part. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace SelmerRank.HigherRecord
variable {A : Type} [CommRing A] (J : Ideal A) (σ : A →+* A)

theorem lower_group_step (h : ∀ x, σ x - x ∈ J^2) (r : ℕ) (x : A) (hx : x ∈ J^r) :
    σ x - x ∈ J^(r+1) := by
  induction r generalizing x with
  | zero => exact Ideal.pow_le_pow_right (by decide : 1 ≤ 2) (h x)
  | succ r ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [map_mul,show σ a * σ b - a * b = (σ a-a)*b + a*(σ b-b) + (σ a-a)*(σ b-b) by ring]
      apply Ideal.add_mem
      · apply Ideal.add_mem
        · rw [pow_succ]
          exact Ideal.mul_mem_mul (ih a ha) hb
        · rw [show r+1+1 = r+2 by omega,pow_add]
          exact Ideal.mul_mem_mul ha (h b)
      · rw [pow_succ]
        exact Ideal.mul_mem_mul (ih a ha) (Ideal.pow_le_self (by decide : 2 ≠ 0) (h b))
    · intro a b ha hb
      rw [map_add,add_sub_add_comm]
      exact Ideal.add_mem _ ha hb

theorem lower_group_iterate (h : ∀ x, σ x - x ∈ J^2) (r : ℕ) (x : A) (hx : σ x - x ∈ J^r)
    (n : ℕ) : σ^[n] x - x - n • (σ x - x) ∈ J^(r+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',succ_nsmul]
    have ha : σ^[n] x - x ∈ J^r := by
      rw [show σ^[n] x - x = (σ^[n] x - x - n • (σ x - x)) + n • (σ x - x) by abel]
      exact (J^r).add_mem (Ideal.pow_le_pow_right (Nat.le_succ r) ih) ((J^r).nsmul_mem hx n)
    have hb := lower_group_step J σ h r _ ha
    rw [map_sub] at hb
    rw [show σ (σ^[n] x) - x - (n • (σ x - x) + (σ x - x)) =
      (σ (σ^[n] x) - σ x - (σ^[n] x - x)) + (σ^[n] x - x - n • (σ x - x)) by abel]
    exact Ideal.add_mem _ hb ih

theorem lower_group_prime_to_order [IsNoetherianRing A] [IsDomain A] (hJ : J ≠ ⊤)
    (h : ∀ x, σ x - x ∈ J^2) (n : ℕ) (hn : IsUnit (n:A))
    (he : ∀ x, σ^[n] x = x) (x : A) : σ x = x := by
  have hx (r : ℕ) : σ x - x ∈ J^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hb := lower_group_iterate J σ h r x ih n
      rw [he,sub_self,zero_sub,neg_mem_iff,nsmul_eq_mul] at hb
      obtain ⟨u,hu⟩ := hn
      rw [←hu] at hb
      have hc := (J^(r+1)).mul_mem_left (u⁻¹:Aˣ).val hb
      rwa [←mul_assoc,Units.inv_mul,one_mul] at hc
  have hz : σ x - x ∈ (⊥ : Ideal A) := by
    rw [←Ideal.iInf_pow_eq_bot_of_isDomain J hJ]
    exact (Submodule.mem_iInf _).mpr hx
  exact sub_eq_zero.mp hz

end SelmerRank.HigherRecord

