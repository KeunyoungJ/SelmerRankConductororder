import SelmerRank.AdelicOrbitMass
import SelmerRank.QuarticTwistedStabilizer

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulAction WeierstrassCurve MulOpposite
open scoped Classical MatrixGroups BigOperators NumberField

namespace SelmerRank

/-- The normalized arithmetic stabilizer sum over the actual adelic
double-coset integral orbits. -/
def NormalizedAdelicOrbitMassEquals {G L X V ι : Type} [Group G] [Group L]
    [MulAction G X] [MulAction L V] (φ : G→*L) (U : Subgroup L) (f : X)
    (j : X→V) (P : V→Prop) (β : ι→L) (N : ℕ) : Prop :=
  ∃ hfin : Finite (BetaIntegralOrbits φ U f j P β),
    letI : Finite (BetaIntegralOrbits φ U f j P β) := hfin
    letI : Fintype (BetaIntegralOrbits φ U f j P β) := Fintype.ofFinite _
    (1:ℝ)/Nat.card (AdmissibleCoset U f j P) *
      (∑ q : BetaIntegralOrbits φ U f j P β,
        (1:ℝ)/Nat.card (stabilizer (betaSubgroup φ U (β q.1)) q.2.out.val))=1/N

namespace QuarticDescent
/-- The actual quartic right action has the rational 2-torsion mass.
The finite adelic product must supply its admissible cosets, class
representatives, and integral predicate. -/
theorem quartic_adelicMass {K : Type} [Field K] [NumberField K] (p : Pair K) (f : Fiber p)
    {L V ι : Type} [Group L] [MulAction L V]
    (φ : (PGL(Fin 2,K))ᵐᵒᵖ →* L) (U : Subgroup L) (j : BinaryQuartic K→V) (P : V→Prop)
    (hP : ∀ (u:L),u∈U→∀ (x:V),P (u • x)↔P x)
    (hj : ∀ (g : (PGL(Fin 2,K))ᵐᵒᵖ) (x : BinaryQuartic K),j (g • x)=(φ g : L) • j x)
    (β : ι→L)
    (cover : ∀ l : L,∃ i : ι,∃ u : U,∃ g : (PGL(Fin 2,K))ᵐᵒᵖ,l=(u:L)*β i*φ g)
    (unique : ∀ i i' : ι,(∃ u : U,∃ g : (PGL(Fin 2,K))ᵐᵒᵖ,β i'=(u:L)*β i*φ g)→i=i')
    [Finite (AdmissibleCoset U f.val j P)] [Nonempty (AdmissibleCoset U f.val j P)] :
    NormalizedAdelicOrbitMassEquals φ U f.val j P β
      (Nat.card {P : (shortCurve p).toAffine.Point // 2 • P=0}) := by
  let : Finite (stabilizer (PGL(Fin 2,K))ᵐᵒᵖ f.val) := (quarticProjectiveStabilizer_bound f.val f.property.2.2).1
  exact betaIntegralOrbit_normalized_mass_of_card φ U f.val j P hP hj β cover unique _
    (rationalStab_card p f)

end QuarticDescent
end SelmerRank
