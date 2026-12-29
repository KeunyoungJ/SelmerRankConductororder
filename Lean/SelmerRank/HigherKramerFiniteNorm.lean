import SelmerRank.HigherKramerTrace

/-! The norm of a nonsquare in a quadratic finite field is a nonsquare. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k l : Type} [Field k] [Field l] [Fintype k] [Fintype l] [Algebra k l]
local notation "i" => algebraMap k l

theorem kramer_finite_conjugate (hf : Module.finrank k l = 2)
    (τ : l ≃ₐ[k] l) (hτ : τ ≠ 1) (x : l) :
    τ x = x ^ Fintype.card k := by
  let s := FiniteField.frobeniusAlgEquivOfAlgebraic k l
  have hs : s ≠ 1 := by
    intro e
    have he : orderOf s = 2 := (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k l).trans hf
    rw [e,orderOf_one] at he
    contradiction
  have he : (Finset.univ : Finset (l ≃ₐ[k] l)) = {1,s} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,←Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,hf,Finset.card_pair hs.symm]
  have ht : τ ∈ ({1,s} : Finset (l ≃ₐ[k] l)) := he ▸ Finset.mem_univ _
  have ht' : τ = s := Finset.mem_singleton.mp ((Finset.mem_insert.mp ht).resolve_left hτ)
  rw [ht']
  rfl

theorem kramer_finite_square (hf : Module.finrank k l = 2)
    (hk : ringChar k ≠ 2) (hl : ringChar l ≠ 2) (τ : l ≃ₐ[k] l) (hτ : τ ≠ 1)
    (x : l) (hx : ¬ IsSquare x) : ∀ y : k, i y = x * τ x → ¬ IsSquare y := by
  intro y hy hy'
  have hx₀ : x ≠ 0 := by intro e; exact hx ⟨0,by rw [e,mul_zero]⟩
  have hy₀ : y ≠ 0 := by
    intro e
    rw [e,map_zero] at hy
    exact mul_ne_zero hx₀ ((map_ne_zero τ).mpr hx₀) hy.symm
  have h₁ := (FiniteField.isSquare_iff hk hy₀).mp hy'
  apply hx
  rw [FiniteField.isSquare_iff hl hx₀,Module.card_eq_pow_finrank (K:=k) (V:=l),hf]
  have h₂ : Fintype.card k ^ 2 / 2 = (1+Fintype.card k)*(Fintype.card k/2) := by
    obtain ⟨n,hn⟩ : ∃ n, Fintype.card k = 2*n+1 := by
      exact ⟨Fintype.card k/2,by have h' := FiniteField.odd_card_of_char_ne_two hk; omega⟩
    rw [hn,show (2*n+1)/2 = n by omega]
    apply Nat.div_eq_of_lt_le
    · nlinarith
    · nlinarith
  rw [h₂,pow_mul,pow_add,pow_one,←kramer_finite_conjugate hf τ hτ,←hy,←map_pow,h₁,map_one]

end SelmerRank.HigherRecord

