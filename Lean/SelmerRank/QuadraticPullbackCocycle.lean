import SelmerRank.ActualQuadraticH1
import SelmerRank.LocalClosurePoints
import SelmerRank.QuadraticTransferLocal

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
open QuadraticTransfer

variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ r : K, r^2 ≠ (d:K))
    (W : WeierstrassCurve K) (m : ℕ)

local notation "L" => QuadraticField d h
local notation "χ" => quadraticGaloisCharacter d
local notation "eG" => quadraticRestrictionEquiv d h
local notation "eP" => extensionGeometricEquiv W (quadraticClosureEquiv d h)

def quadraticPullbackCocycle (c : TorsionCocycle (W⁄L) m) (σ : (χ).ker) : GeometricPoints W :=
  (eP).symm (c.val ((eG).symm σ))

theorem quadraticPullbackCocycle_cocycle (c : TorsionCocycle (W⁄L) m) (σ τ : (χ).ker) :
    quadraticPullbackCocycle d h W m c (σ*τ) =
      quadraticPullbackCocycle d h W m c σ +
        galoisEndAction W σ (quadraticPullbackCocycle d h W m c τ) := by
  apply (eP).injective
  unfold quadraticPullbackCocycle
  rw [AddEquiv.apply_symm_apply,map_mul,c.cocycle,map_add,AddEquiv.apply_symm_apply]
  have he := extensionGeometricEquiv_galois W (quadraticClosureEquiv d h) ((eG).symm σ)
    ((eP).symm (c.val ((eG).symm τ)))
  have hσ : restriction (quadraticClosureEquiv d h).toAlgHom ((eG).symm σ) = σ.val :=
    congrArg Subtype.val ((eG).apply_symm_apply σ)
  rw [hσ,AddEquiv.apply_symm_apply] at he
  rw [galoisEndAction_apply,he]


end SelmerRank
