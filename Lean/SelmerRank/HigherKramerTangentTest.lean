import SelmerRank.HigherKramerIsolatedSign
import SelmerRank.HigherKramerBaseSquare

/-! At an odd pair order only the unit tangent factor
can be a square in the base field. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerTangentTestChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_tangent_test (hv : (6:𝓞 K) ∉ v.asIdeal)
    (g C : F) (hg : w (g/2) = 1) (hD : w (g^2-4*C) < 1)
    (ho : ¬ (2:ℤ) ∣ completionOrder v (g^2-4*C)) :
    (∃ u : F, u^2 = C ∧ ∃ m : F, m^2 = g+2*u) ↔ ∃ z : F, z^2 = g/2 := by
  let D := g^2-4*C
  have h₄ := (localTame_constants v hv).2.1
  have hg' : w (2*g) = 1 := by
    rw [show 2*g = 4*(g/2) by ring,map_mul,h₄,hg,one_mul]
  have h₁ (u : F) (hu : u^2 = C) :
      w (g+2*u) < 1 ∨ w (g-2*u) < 1 := by
    have hh : w ((g+2*u)*(g-2*u)) < 1 := by
      rw [show (g+2*u)*(g-2*u) = D by unfold D; linear_combination -4*hu]
      exact hD
    rw [map_mul] at hh
    by_contra! hn
    exact hh.not_ge (one_le_mul_of_one_le_of_one_le hn.1 hn.2)
  have h₃ (u : F) (hu : w (g-2*u) < 1) :
      (∃ m : F, m^2 = g+2*u) ↔ ∃ z : F, z^2 = g/2 := by
    obtain ⟨_,s,hs,hs'⟩ := kramer_near_unit v hv (2*g) (-(g-2*u)) hg' (by rw [(w).map_neg]; exact hu)
    rw [show 2*g+ -(g-2*u) = g+2*u by ring,show 2*g = (g/2)*2^2 by ring, mul_assoc,←mul_pow] at hs'
    rw [hs',kramer_sq_mul _ _ (mul_ne_zero (by norm_num) hs)]
  constructor
  · rintro ⟨u,hu,m,hm⟩
    have hn : w (g+2*u) < 1 → False := by
      intro hz
      have hd : D ≠ 0 := fun e => ho (by rw [show g^2-4*C = 0 from e,completionOrder,map_zero,WithZero.log_zero]; decide)
      have h₅ : w (g-2*u) = 1 := by
        rw [show g-2*u = 2*g+ -(g+2*u) by ring,(w).map_add_eq_of_lt_left (by rw [(w).map_neg,hg']; exact hz),hg']
      have h₆ : (g+2*u)*(g-2*u) = D := by unfold D; linear_combination -4*hu
      obtain ⟨h₇,h₈⟩ := mul_ne_zero_iff.mp (h₆.trans_ne hd)
      apply ho
      rw [completionOrder,←show (g+2*u)*(g-2*u) = g^2-4*C from h₆,map_mul,
        WithZero.log_mul ((w).ne_zero_iff.mpr h₇) ((w).ne_zero_iff.mpr h₈),h₅,WithZero.log_one,
        ←hm,map_pow,WithZero.log_pow,nsmul_eq_mul]
      omega
    exact (h₃ u ((h₁ _ hu).resolve_left hn)).mp ⟨m,hm⟩
  · intro hs
    obtain ⟨u,hu⟩ := kramer_square_perturb v hv (g/2) (D/4)
      (by rw [map_div₀,h₄,div_one,hg,one_pow]; exact hD)
    have h₅ : u^2 = C := by unfold D at hu; linear_combination hu
    rcases h₁ u h₅ with h|h
    · exact ⟨-u,by rw [neg_sq,h₅],(h₃ _ (by rw [mul_neg,sub_neg_eq_add]; exact h)).mpr hs⟩
    · exact ⟨u,h₅,(h₃ _ h).mpr hs⟩

end SelmerRank.HigherRecord

