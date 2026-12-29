import SelmerRank.QuadraticCocycleTransfer

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank
namespace QuadraticTransfer

variable {G M : Type} [Group G] [AddCommGroup M]
variable (χ : G →* Multiplicative (ZMod 2)) (τ : G)
variable (hτ : Multiplicative.toAdd (χ τ) = 1)
variable (ρ : G →* AddMonoid.End M)

theorem zmodTwo_sum (f : ZMod 2 → M) : ∑ t, f t = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0,1} := by decide
  rw [h,Finset.sum_pair (by decide)]

def bitSign (t : ZMod 2) : ℤ := if t = 0 then 1 else -1

theorem bitSign_zero : bitSign 0 = 1 := rfl

theorem bitSign_one : bitSign 1 = -1 := by decide

theorem bitSign_add (s t : ZMod 2) : bitSign (s+t) = bitSign s * bitSign t := by
  have h (a : ZMod 2) : a=0 ∨ a=1 := by revert a; decide
  rcases h s with rfl|rfl <;> rcases h t with rfl|rfl <;> decide

theorem bitSign_sq (t : ZMod 2) : bitSign t * bitSign t = 1 := by
  have h : t+t=0 := by rw [← two_mul,show (2:ZMod 2)=0 by decide,zero_mul]
  rw [← bitSign_add,h,bitSign_zero]

def signTwist : G →* AddMonoid.End M where
  toFun g := bitSign (bit χ g) • ρ g
  map_one' := by
    change bitSign (bit χ 1) • ρ 1 = 1
    rw [bit_one,bitSign_zero,one_smul,map_one]
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro x
    change bitSign (bit χ (g*h)) • ρ (g*h) x =
      bitSign (bit χ g) • ρ g (bitSign (bit χ h) • ρ h x)
    rw [bit_mul,bitSign_add,mul_smul,map_mul]
    change bitSign (bit χ g) • (bitSign (bit χ h) • ρ g (ρ h x)) = _
    rw [map_zsmul]

theorem signTwist_apply (g : G) (x : M) :
    signTwist χ ρ g x = bitSign (bit χ g) • ρ g x := rfl

theorem signTwist_on_ker (g : χ.ker) (x : M) :
    signTwist χ ρ g x = ρ g x := by
  rw [signTwist_apply,bit_ker,bitSign_zero,one_smul]

theorem signTwist_twice : signTwist χ (signTwist χ ρ) = ρ := by
  ext g x
  rw [signTwist_apply,signTwist_apply,smul_smul,bitSign_sq,one_smul]

/-- The mixed transfer of the restriction of a cocycle has zero class. -/
theorem signedTransfer_restrict (c : G → M)
    (hc : ∀ a b : G, c (a*b) = c a + ρ a (c b)) (g : G) :
    transfer χ τ hτ (signTwist χ ρ) (fun h => c h) g =
      signTwist χ ρ g (∑ t : ZMod 2, bitSign t • c (rep τ t)) -
        ∑ t : ZMod 2, bitSign t • c (rep τ t) := by
  have ht (t : ZMod 2) :
      ρ (rep τ (bit χ g+t)) (c (factor χ τ hτ g t)) =
        c g + ρ g (c (rep τ t)) - c (rep τ (bit χ g+t)) := by
    have h := congrArg c (rep_factor χ τ hτ g t)
    rw [hc,hc] at h
    rw [← h]
    abel
  simp only [transfer,signTwist_apply,bit_rep χ τ hτ,ht,zsmul_sub,zsmul_add,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have h₀ : (∑ t : ZMod 2, bitSign (bit χ g+t) • c g) = 0 := by
    rw [zmodTwo_sum,add_zero,bitSign_add,bitSign_one,mul_neg_one,neg_smul,add_neg_cancel]
  have h₁ : (∑ t : ZMod 2, bitSign (bit χ g+t) • ρ g (c (rep τ t))) =
      bitSign (bit χ g) • ρ g (∑ t : ZMod 2, bitSign t • c (rep τ t)) := by
    rw [map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [bitSign_add,mul_smul,map_zsmul]
  have h₂ : (∑ t : ZMod 2, bitSign (bit χ g+t) • c (rep τ (bit χ g+t))) =
      ∑ t : ZMod 2, bitSign t • c (rep τ t) :=
    Equiv.sum_comp (Equiv.addLeft (bit χ g)) (fun t => bitSign t • c (rep τ t))
  rw [h₀,h₁,h₂,zero_add]

/-- In the other direction the two transfers add to twice the original cocycle. -/
theorem restrict_transfers_sum (c : χ.ker → M) (g : χ.ker) :
    transfer χ τ hτ ρ c g + transfer χ τ hτ (signTwist χ ρ) c g = 2 • c g := by
  simp only [transfer,bit_ker,zero_add,signTwist_apply,bit_rep χ τ hτ,zmodTwo_sum,
    bitSign_zero,bitSign_one,one_smul,neg_one_smul,rep_zero,rep_one,map_one]
  have he : factor χ τ hτ g 0 = g := by
    apply Subtype.ext
    change (rep τ (bit χ g+0))⁻¹ * g * rep τ 0 = g
    rw [bit_ker,add_zero,rep_zero]
    simp
  rw [he]
  change c g + ρ τ (c (factor χ τ hτ g 1)) +
    (c g + -ρ τ (c (factor χ τ hτ g 1))) = _
  abel

end QuadraticTransfer
end SelmerRank
