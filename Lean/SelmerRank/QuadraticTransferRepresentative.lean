import SelmerRank.ActualQuadraticH1

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank
namespace QuadraticTransfer

variable {G M : Type} [Group G] [AddCommGroup M]
variable (χ : G →* Multiplicative (ZMod 2)) (τ υ : G)
variable (hτ : Multiplicative.toAdd (χ τ) = 1)
variable (hυ : Multiplicative.toAdd (χ υ) = 1)
variable (ρ : G →* AddMonoid.End M)

def repChange (t : ZMod 2) : χ.ker :=
  ⟨(rep τ t)⁻¹ * rep υ t,by
    change bit χ _ = 0
    rw [bit_mul,bit_inv,bit_rep χ τ hτ,bit_rep χ υ hυ,neg_add_cancel]⟩

theorem repChange_mul (t : ZMod 2) :
    rep τ t * (repChange χ τ υ hτ hυ t : G) = rep υ t := by
  change rep τ t*((rep τ t)⁻¹*rep υ t) = rep υ t
  group

theorem factor_change (g : G) (t : ZMod 2) :
    repChange χ τ υ hτ hυ (bit χ g+t) * factor χ υ hυ g t =
      factor χ τ hτ g t * repChange χ τ υ hτ hυ t := by
  apply Subtype.ext
  change ((rep τ (bit χ g+t))⁻¹*rep υ (bit χ g+t)) *
      ((rep υ (bit χ g+t))⁻¹*g*rep υ t) =
      ((rep τ (bit χ g+t))⁻¹*g*rep τ t)*((rep τ t)⁻¹*rep υ t)
  group

/-- A change of coset representatives changes a transfer by a coboundary. -/
theorem transfer_rep_change (c : χ.ker → M)
    (hc : ∀ a b : χ.ker, c (a*b) = c a + ρ a (c b)) (g : G) :
    transfer χ υ hυ ρ c g = transfer χ τ hτ ρ c g +
      (ρ g (∑ t : ZMod 2, ρ (rep τ t) (c (repChange χ τ υ hτ hυ t))) -
        ∑ t : ZMod 2, ρ (rep τ t) (c (repChange χ τ υ hτ hυ t))) := by
  have he (t : ZMod 2) :
      ρ (rep υ (bit χ g+t)) (c (factor χ υ hυ g t)) =
        ρ (rep τ (bit χ g+t)) (c (factor χ τ hτ g t)) +
        ρ g (ρ (rep τ t) (c (repChange χ τ υ hτ hυ t))) -
        ρ (rep τ (bit χ g+t)) (c (repChange χ τ υ hτ hυ (bit χ g+t))) := by
    have hh := congrArg c (factor_change χ τ υ hτ hυ g t)
    rw [hc,hc] at hh
    have hh' := congrArg (ρ (rep τ (bit χ g+t))) hh
    rw [map_add,map_add] at hh'
    have h₁ : (ρ (rep τ (bit χ g+t)) : AddMonoid.End M) *
        ρ (repChange χ τ υ hτ hυ (bit χ g+t)) = ρ (rep υ (bit χ g+t)) := by
      rw [← map_mul,repChange_mul]
    have h₂ : ρ (rep τ (bit χ g+t)) * ρ (factor χ τ hτ g t) = ρ g * ρ (rep τ t) := by
      rw [← map_mul,rep_factor,map_mul]
    change _ + (ρ (rep τ (bit χ g+t)) * ρ (repChange χ τ υ hτ hυ (bit χ g+t))) _ =
      _ + (ρ (rep τ (bit χ g+t)) * ρ (factor χ τ hτ g t)) _ at hh'
    rw [h₁,h₂] at hh'
    change _ + ρ (rep υ (bit χ g+t)) _ = _ + ρ g (ρ (rep τ t) _) at hh'
    rw [← hh']
    abel
  simp only [transfer,he,Finset.sum_sub_distrib,Finset.sum_add_distrib,map_sum]
  have hsum : (∑ t : ZMod 2, ρ (rep τ (bit χ g+t)) (c (repChange χ τ υ hτ hυ (bit χ g+t)))) =
      ∑ t : ZMod 2, ρ (rep τ t) (c (repChange χ τ υ hτ hυ t)) :=
    Equiv.sum_comp (Equiv.addLeft (bit χ g)) (fun t => ρ (rep τ t) (c (repChange χ τ υ hτ hυ t)))
  rw [hsum]
  abel

end QuadraticTransfer
end SelmerRank
