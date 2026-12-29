import SelmerRank.HigherSwanUniformizer
import Mathlib.LinearAlgebra.Lagrange

/-! Interpolation at the conjugates of a uniformizer under inertia.
The residue field power supplies successive integral approximations. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open IsLocalRing Polynomial
open scoped Classical
namespace SelmerRank.HigherRecord
variable {A : Type} [CommRing A] [IsLocalRing A] [Fintype (ResidueField A)]
local notation "J" => IsLocalRing.maximalIdeal A
local notation "q" => Fintype.card (ResidueField A)
variable {ι : Type} (σ : ι → A →+* A)

theorem lower_polynomial_near (π : A) (hπ : J = Ideal.span {π})
    (h : ∀ i x, σ i x - x ∈ J) (k : ℕ) (x : A) :
    ∃ P : Polynomial A, ∀ i, σ i x - P.eval (σ i π) ∈ (J)^k := by
  induction k generalizing x with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      exact ⟨C x,by simpa using fun i => h i x⟩
    obtain ⟨b,hb⟩ := lower_residue_decompose π hπ x
    obtain ⟨P,hP⟩ := ih x
    obtain ⟨Q,hQ⟩ := ih b
    refine ⟨P^q + X*Q,fun i => ?_⟩
    rw [eval_add,eval_pow,eval_mul,eval_X,
      show σ i x - (P.eval (σ i π)^q + σ i π * Q.eval (σ i π)) =
        (σ i x ^ q - P.eval (σ i π)^q) + (σ i b - Q.eval (σ i π)) * σ i π by
        have e := congrArg (σ i) hb
        rw [map_add,map_mul,map_pow] at e
        linear_combination e]
    have hp : σ i π ∈ J := by
      have hp' : π ∈ J := by rw [hπ]; exact Ideal.subset_span (Set.mem_singleton _)
      exact (sub_add_cancel (σ i π) π) ▸ Ideal.add_mem _ (h i π) hp'
    exact Ideal.add_mem _ (lower_residue_power (Nat.pos_of_ne_zero hk) _ _ (hP i))
      (by rw [pow_succ]; exact Ideal.mul_mem_mul (hQ i) hp)


variable [Fintype ι]

theorem lower_interpolate (π : A) (hπ : J = Ideal.span {π}) (h : ∀ i x, σ i x - x ∈ J)
    (d : ℕ) (hd : ∀ i, (J)^d ≤ Ideal.span
      {(Lagrange.nodal (Finset.univ.erase i) (fun j => σ j π)).eval (σ i π)}) (x : A) :
    ∃ P : Polynomial A, ∀ i, P.eval (σ i π) = σ i x := by
  obtain ⟨P,hP⟩ := lower_polynomial_near σ π hπ h d x
  let N := fun i => Lagrange.nodal (Finset.univ.erase i) (fun j => σ j π)
  have hh (i : ι) : (N i).eval (σ i π) ∣ σ i x - P.eval (σ i π) :=
    Ideal.mem_span_singleton.mp (hd i (hP i))
  choose b hb using hh
  refine ⟨P + ∑ i, C (b i) * N i,fun i => ?_⟩
  rw [eval_add,eval_finsetSum,Finset.sum_eq_single i]
  · rw [eval_mul,eval_C,mul_comm,←hb]
    abel
  · intro j _ hji
    rw [eval_mul,show (N j).eval (σ i π) = 0 from Lagrange.eval_nodal_at_node
      (v:=fun k => σ k π) (Finset.mem_erase.mpr ⟨Ne.symm hji,Finset.mem_univ i⟩),mul_zero]
  · simp

end SelmerRank.HigherRecord
