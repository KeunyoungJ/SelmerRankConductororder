import SelmerRank.PfaffianDiscriminantCoefficients
import SelmerRank.IrreducibleDiscriminantData
import SelmerRank.HomogeneousDiscriminantScale

set_option autoImplicit false
noncomputable section
open scoped Classical NumberField

namespace SelmerRank

/-- Published input: Fisher, The invariants of a genus one curve,
Proc. Lond. Math. Soc. 97 (2008), §8, determinant formula following
Algorithm 8.5, together with the irreducibility of the discriminant
used in Lemma 8.4. The determinant is a nonzero scalar multiple
of the degree-sixty discriminant over Q. The Lean polynomial is
the actual signed-Pfaffian and differential-quadric determinant. -/
def FisherPfaffianDiscriminantInput : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom ℚ) pfaffianDiscriminantPolynomial)

def pfaffianDiscriminantData (h : FisherPfaffianDiscriminantInput) :
    HomogeneousDiscriminant 49 60 :=
  (exists_homogeneousDiscriminant_of_irreducible pfaffianDiscriminantPolynomial
    pfaffianDiscriminantPolynomial_homogeneous (by decide) h).choose

theorem pfaffianDiscriminantData_polynomial (h : FisherPfaffianDiscriminantInput) :
    (pfaffianDiscriminantData h).polynomial=pfaffianDiscriminantPolynomial :=
  (exists_homogeneousDiscriminant_of_irreducible pfaffianDiscriminantPolynomial
    pfaffianDiscriminantPolynomial_homogeneous (by decide) h).choose_spec

theorem pfaffianDiscriminantData_eval (h : FisherPfaffianDiscriminantInput)
    {R : Type} [CommRing R] (x : Fin 50→R) :
    (pfaffianDiscriminantData h).eval x=pfaffianDiscriminant x := by
  unfold HomogeneousDiscriminant.eval HomogeneousDiscriminant.poly
  rw [pfaffianDiscriminantData_polynomial,pfaffianDiscriminantPolynomial_eval]

def pfaffianScaledDiscriminantData (h : FisherPfaffianDiscriminantInput) : HomogeneousDiscriminant 49 60 :=
  (pfaffianDiscriminantData h).scale 68024448 (by decide)

theorem pfaffianScaledDiscriminantData_eval (h : FisherPfaffianDiscriminantInput)
    {R : Type} [CommRing R] (x : Fin 50→R) :
    (pfaffianScaledDiscriminantData h).eval x=68024448*pfaffianDiscriminant x := by
  rw [pfaffianScaledDiscriminantData,HomogeneousDiscriminant.scale_eval,pfaffianDiscriminantData_eval]
  norm_num

variable {K : Type} [Field K] [NumberField K]

/-- The level-five R3/R6 local mass series, at the actual determinant
discriminant scaled to 6^12 times the usual discriminant (up to sign).
All fixed exceptional places are retained in the deep valuation bound. -/
theorem pfaffianBadIdealSeries_summable (h : FisherPfaffianDiscriminantInput) :
    Summable (fun I : NonzeroIntegralIdeal K=>(I.val.absNorm:ℝ)^(1/240:ℝ)*
      representationIdealMass (pfaffianScaledDiscriminantData h).badMass I) := by
  exact_mod_cast (pfaffianScaledDiscriminantData h).badIdealSeries_summable (K:=K) (by decide) (by decide)

end SelmerRank
