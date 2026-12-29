import SelmerRank.QuarticSmoothChartRoots
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.GaussLemma

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Polynomial

namespace SelmerRank
variable (K : Type) [CommRing K] [IsDomain K]

def quarticUniversalPolynomial : Polynomial (MvPolynomial (Fin 5) K) :=
  (BinaryQuartic.ofCoeffs (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) K)).affinePolynomial

theorem quarticUniversalPolynomial_natDegree :
    (quarticUniversalPolynomial K).natDegree = 4 := by
  apply le_antisymm (BinaryQuartic.affinePolynomial_degree_le _)
  apply le_natDegree_of_ne_zero
  simp [BinaryQuartic.affinePolynomial, BinaryQuartic.ofCoeffs,
    coeff_add, coeff_C_mul, coeff_X_pow]

private def quarticUniversalLinearBlock : MvPolynomial (Option (Fin 5)) K :=
  let X := MvPolynomial.X (some (4 : Fin 5))
  MvPolynomial.X (some 0) * X^4 + MvPolynomial.X (some 1) * X^3 +
    MvPolynomial.X (some 2) * X^2 + MvPolynomial.X (some 3) * X

theorem quarticUniversalPolynomial_irreducible : Irreducible (quarticUniversalPolynomial K) := by
  let e := (MvPolynomial.renameEquiv K (Equiv.swap (none : Option (Fin 5)) (some 4))).trans
    (MvPolynomial.optionEquivLeft K (Fin 5))
  let f := MvPolynomial.X none + quarticUniversalLinearBlock K
  have hf₁ : (MvPolynomial.optionEquivLeft K (Fin 5)) f =
      Polynomial.X - Polynomial.C (-(MvPolynomial.X 0 * MvPolynomial.X 4^4 +
        MvPolynomial.X 1 * MvPolynomial.X 4^3 + MvPolynomial.X 2 * MvPolynomial.X 4^2 +
        MvPolynomial.X 3 * MvPolynomial.X 4)) := by
    simp [f, quarticUniversalLinearBlock]
    ring
  have hf₂ : e f = quarticUniversalPolynomial K := by
    norm_num [e, f, quarticUniversalLinearBlock, quarticUniversalPolynomial,
      BinaryQuartic.affinePolynomial, BinaryQuartic.ofCoeffs, Equiv.swap_apply_def]
    ring
  rw [← hf₂]
  apply (MulEquiv.irreducible_iff e.toMulEquiv).2
  apply (MulEquiv.irreducible_iff (MvPolynomial.optionEquivLeft K (Fin 5)).toMulEquiv).1
  change Irreducible ((MvPolynomial.optionEquivLeft K (Fin 5)) f)
  rw [hf₁]
  exact Polynomial.irreducible_X_sub_C _

omit [IsDomain K] in
theorem quarticUniversalPolynomial_specialize (x : Fin 5 → K) :
    (quarticUniversalPolynomial K).map (MvPolynomial.eval x) =
      (BinaryQuartic.ofCoeffs x).affinePolynomial := by
  simp [quarticUniversalPolynomial, BinaryQuartic.affinePolynomial, BinaryQuartic.ofCoeffs]

omit [CommRing K] [IsDomain K] in
theorem quarticUniversalPolynomial_irreducible_fraction (L : Type) [Field L] :
    Irreducible ((quarticUniversalPolynomial L).map
      (algebraMap _ (FractionRing (MvPolynomial (Fin 5) L)))) := by
  have hp := quarticUniversalPolynomial_irreducible L
  have hprim := hp.isPrimitive (by rw [quarticUniversalPolynomial_natDegree]; decide)
  exact (hprim.irreducible_iff_irreducible_map_fraction_map).1 hp

end SelmerRank
