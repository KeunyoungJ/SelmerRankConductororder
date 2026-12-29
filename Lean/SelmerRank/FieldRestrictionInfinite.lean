import SelmerRank.FieldRestrictionSelmer
import SelmerRank.InfiniteSelmer

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (W : WeierstrassCurve K) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (p : ℕ)

/-- Restriction on the actual direct limit of finite-power Selmer groups. -/
def fieldRestrictInfiniteSelmer : InfiniteSelmer W p →ₗ[ℤ] InfiniteSelmer (W⁄L) p :=
  DirectLimit.Module.lift ℤ ℕ _ (selmerPowMap W p)
    (fun j => (infiniteSelmerOf (W⁄L) p j).comp (fieldRestrictSelmer W i (p^j)).toIntLinearMap)
    (by
      intro j k h a
      change infiniteSelmerOf (W⁄L) p k
        (fieldRestrictSelmer W i (p^k) (selmerRaise (pow_dvd_pow p h) a)) =
        infiniteSelmerOf (W⁄L) p j (fieldRestrictSelmer W i (p^j) a)
      rw [fieldRestrictSelmer_raise]
      exact DirectLimit.Module.of_f (hij := h))

theorem fieldRestrictInfiniteSelmer_of (j : ℕ) (a : SelmerClasses W (p^j)) :
    fieldRestrictInfiniteSelmer W i p (infiniteSelmerOf W p j a) =
      infiniteSelmerOf (W⁄L) p j (fieldRestrictSelmer W i (p^j) a) := rfl

end SelmerRank
