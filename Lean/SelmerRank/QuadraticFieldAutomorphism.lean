import SelmerRank.QuadraticGaloisSubgroup

set_option autoImplicit false
noncomputable section
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ r : K, r^2 ≠ (d:K))
local notation "LQ" => QuadraticField d h
local notation "a" => quadraticClosureEquiv d h

/-- Conjugate the absolute Galois automorphism by the selected
equivalence of algebraic closures. -/
def quadraticLiftAut (τ : GaloisAut K) : AlgebraicClosure LQ ≃ₐ[K] AlgebraicClosure LQ :=
  ((a).symm.trans τ).trans a

def quadraticFieldAut (τ : GaloisAut K) : LQ ≃ₐ[K] LQ :=
  (quadraticLiftAut d h τ).restrictNormal LQ

theorem quadraticFieldAut_commutes (τ : GaloisAut K) (x : LQ) :
    quadraticLiftAut d h τ (algebraMap LQ (AlgebraicClosure LQ) x) =
      algebraMap LQ (AlgebraicClosure LQ) (quadraticFieldAut d h τ x) :=
  ((quadraticLiftAut d h τ).restrictNormal_commutes LQ x).symm

theorem quadraticLiftAut_comp (τ : GaloisAut K) (x : AlgebraicClosure K) :
    quadraticLiftAut d h τ (a x) = a (τ x) := by
  change a (τ ((a).symm (a x))) = _
  rw [(a).symm_apply_apply]

end SelmerRank
