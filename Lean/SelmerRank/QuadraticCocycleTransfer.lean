import SelmerRank.SquareTwistParity

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank
namespace QuadraticTransfer

variable {G M : Type} [Group G] [AddCommGroup M]
variable (χ : G →* Multiplicative (ZMod 2)) (τ : G)
variable (hτ : Multiplicative.toAdd (χ τ) = 1)

/-- The two quotient coordinates and chosen representatives of an index-two subgroup. -/
def bit (g : G) : ZMod 2 := Multiplicative.toAdd (χ g)

theorem bit_mul (g h : G) : bit χ (g*h) = bit χ g + bit χ h := by
  exact congrArg Multiplicative.toAdd (map_mul χ g h)

theorem bit_inv (g : G) : bit χ g⁻¹ = -bit χ g :=
  congrArg Multiplicative.toAdd (map_inv χ g)

theorem bit_one : bit χ 1 = 0 := congrArg Multiplicative.toAdd (map_one χ)

def rep (t : ZMod 2) : G := if t = 0 then 1 else τ

theorem rep_zero : rep τ 0 = 1 := by simp [rep]

theorem rep_one : rep τ 1 = τ := by simp [rep]

include hτ in
theorem bit_rep (t : ZMod 2) : bit χ (rep τ t) = t := by
  fin_cases t
  · change bit χ (rep τ 0) = 0
    rw [rep_zero,bit_one]
  · change bit χ (rep τ 1) = 1
    rw [rep_one]
    exact hτ

theorem bit_ker (g : χ.ker) : bit χ g = 0 :=
  congrArg Multiplicative.toAdd g.property

def factor (g : G) (t : ZMod 2) : χ.ker :=
  ⟨(rep τ (bit χ g+t))⁻¹ * g * rep τ t,by
    change χ _ = 1
    apply Multiplicative.toAdd.injective
    change bit χ _ = 0
    rw [bit_mul,bit_mul,bit_inv,bit_rep χ τ hτ,bit_rep χ τ hτ]
    abel⟩

theorem factor_mul (g h : G) (t : ZMod 2) :
    factor χ τ hτ (g*h) t =
      factor χ τ hτ g (bit χ h+t) * factor χ τ hτ h t := by
  apply Subtype.ext
  change (rep τ (bit χ (g*h)+t))⁻¹ * (g*h) * rep τ t =
    ((rep τ (bit χ g+(bit χ h+t)))⁻¹*g*rep τ (bit χ h+t)) *
      ((rep τ (bit χ h+t))⁻¹*h*rep τ t)
  rw [bit_mul,add_assoc]
  group

theorem rep_factor (g : G) (t : ZMod 2) :
    rep τ (bit χ g+t) * (factor χ τ hτ g t : G) = g * rep τ t := by
  change rep τ (bit χ g+t) * ((rep τ (bit χ g+t))⁻¹*g*rep τ t) = _
  group

variable (ρ : G →* AddMonoid.End M)

def transfer (c : χ.ker → M) (g : G) : M :=
  ∑ t : ZMod 2, ρ (rep τ (bit χ g+t)) (c (factor χ τ hτ g t))

theorem transfer_add (c c' : χ.ker → M) (g : G) :
    transfer χ τ hτ ρ (fun h => c h+c' h) g =
      transfer χ τ hτ ρ c g + transfer χ τ hτ ρ c' g := by
  simp [transfer,Finset.sum_add_distrib]

theorem transfer_nsmul (c : χ.ker → M) (n : ℕ) (g : G) :
    transfer χ τ hτ ρ (fun h => n • c h) g = n • transfer χ τ hτ ρ c g := by
  simp [transfer,Finset.smul_sum]

theorem transfer_cocycle (c : χ.ker → M)
    (hc : ∀ a b : χ.ker, c (a*b) = c a + ρ a (c b)) (g h : G) :
    transfer χ τ hτ ρ c (g*h) =
      transfer χ τ hτ ρ c g + ρ g (transfer χ τ hτ ρ c h) := by
  simp only [transfer,factor_mul,bit_mul,add_assoc,hc,map_add,Finset.sum_add_distrib]
  congr 1
  · exact Equiv.sum_comp (Equiv.addLeft (bit χ h))
      (fun t : ZMod 2 => ρ (rep τ (bit χ g+t)) (c (factor χ τ hτ g t)))
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro t _
    change (ρ (rep τ (bit χ g+(bit χ h+t))) * ρ (factor χ τ hτ g (bit χ h+t))) _ = _
    rw [← map_mul,rep_factor,map_mul]
    rfl

/-- The corestriction of a coboundary is the coboundary of its trace. -/
theorem transfer_coboundary (P : M) (g : G) :
    transfer χ τ hτ ρ (fun h => ρ h P-P) g =
      ρ g (∑ t : ZMod 2, ρ (rep τ t) P) - ∑ t : ZMod 2, ρ (rep τ t) P := by
  simp only [transfer,map_sub,Finset.sum_sub_distrib,map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    change (ρ (rep τ (bit χ g+t)) * ρ (factor χ τ hτ g t)) P = _
    rw [← map_mul,rep_factor,map_mul]
    rfl
  · exact Equiv.sum_comp (Equiv.addLeft (bit χ g)) (fun t : ZMod 2 => ρ (rep τ t) P)

/-- Corestriction after restriction is multiplication by two in cohomology. -/
theorem transfer_restrict (c : G → M)
    (hc : ∀ a b : G, c (a*b) = c a + ρ a (c b)) (g : G) :
    transfer χ τ hτ ρ (fun h => c h) g =
      2 • c g + (ρ g (∑ t : ZMod 2, c (rep τ t)) - ∑ t : ZMod 2, c (rep τ t)) := by
  have ht (t : ZMod 2) :
      ρ (rep τ (bit χ g+t)) (c (factor χ τ hτ g t)) =
        c g + ρ g (c (rep τ t)) - c (rep τ (bit χ g+t)) := by
    have h := congrArg c (rep_factor χ τ hτ g t)
    rw [hc,hc] at h
    rw [← h]
    abel
  simp only [transfer,ht,Finset.sum_sub_distrib,Finset.sum_add_distrib,map_sum,Finset.sum_const]
  rw [Finset.card_univ,ZMod.card]
  have he : (∑ t : ZMod 2, c (rep τ (bit χ g+t))) = ∑ t : ZMod 2, c (rep τ t) :=
    Equiv.sum_comp (Equiv.addLeft (bit χ g)) (fun t : ZMod 2 => c (rep τ t))
  rw [he]
  abel

end QuadraticTransfer
end SelmerRank
