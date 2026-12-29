import SelmerRank.QuadraticSignedTransfer

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank
namespace QuadraticTransfer

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M]
variable (χ : G →* Multiplicative (ZMod 2)) (τ : G)
variable (hτ : Multiplicative.toAdd (χ τ) = 1)
variable (hχ : IsLocallyConstant (bit χ))
variable (ρ : G →* AddMonoid.End M)

include hχ in
theorem factor_continuous (t : ZMod 2) :
    Continuous (fun g => factor χ τ hτ g t) := by
  have h : Continuous (fun g => rep τ (bit χ g+t)) :=
    (hχ.comp (fun z => rep τ (z+t))).continuous
  exact (h.inv.mul continuous_id |>.mul continuous_const).subtype_mk _

include hχ in
theorem transfer_locallyConstant (c : χ.ker → M) (hc : IsLocallyConstant c) :
    IsLocallyConstant (transfer χ τ hτ ρ c) := by
  have h (t : ZMod 2) : IsLocallyConstant (fun g =>
      ρ (rep τ (bit χ g+t)) (c (factor χ τ hτ g t))) :=
    (hχ.comp (fun z => rep τ (z+t))).comp₂
      (hc.comp_continuous (factor_continuous χ τ hτ hχ t)) (fun r x => ρ r x)
  have he : transfer χ τ hτ ρ c = fun g =>
      ρ (rep τ (bit χ g+0)) (c (factor χ τ hτ g 0)) +
      ρ (rep τ (bit χ g+1)) (c (factor χ τ hτ g 1)) := by
    funext g
    exact zmodTwo_sum _
  rw [he]
  exact (h 0).comp₂ (h 1) (· + ·)

end QuadraticTransfer
end SelmerRank
