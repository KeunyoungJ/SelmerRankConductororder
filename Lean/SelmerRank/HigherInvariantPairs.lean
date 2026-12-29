import SelmerRank.InvariantPairIdealFactor
import SelmerRank.TernaryCubicDiscriminantNormalization
import SelmerRank.PfaffianLocalSeries

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open MvPolynomial
open scoped Classical NumberField

namespace SelmerRank
/-- Fisher, Lemma 4.15, Theorem 4.4 and §7.2. The integer invariants
c4,c6 satisfy the discriminant relation for the explicit determinant.
The sign and factor -8 include the unscaled Hessian convention and
the Weierstrass normalization verified in
TernaryCubicDiscriminantNormalization. -/
def FisherCubicIntegralInvariantsInput : Prop :=
  ∃ c4 c6 : MvPolynomial (Fin 10) ℤ,
    ternaryCubicDiscriminantData.polynomial= -8*(c4^3-c6^2)

/-- Fisher, Lemma 4.15, Theorem 4.4 and §8 after Algorithm 8.5.
The actual Pfaffian/differential-quadrics determinant is ±32Δ,
so the sign is retained as an explicit choice. -/
def FisherPfaffianIntegralInvariantsInput : Prop :=
  ∃ (c4 c6 : MvPolynomial (Fin 50) ℤ) (s : ℤ), (s=1∨s= -1) ∧
    c4^3-c6^2=MvPolynomial.C (54*s)*pfaffianDiscriminantPolynomial

theorem invariantPair_clearing (d : ℕ) (c4 c6 : MvPolynomial (Fin d) ℤ) :
    -16*(4*(-27*c4)^3+27*(-54*c6)^2)=1259712*(c4^3-c6^2) := by ring

theorem ternaryCubicDeltaStarInvariantPair (h : FisherCubicIntegralInvariantsInput) :
    Nonempty (IntegralInvariantDiscriminant ternaryCubicDeltaStarData) := by
  obtain ⟨c4,c6,h⟩ := h
  refine ⟨⟨-27*c4,-54*c6,?_⟩⟩
  change MvPolynomial.C (-157464:ℤ)*ternaryCubicDiscriminantData.polynomial=_
  rw [h,invariantPair_clearing]
  rw [show MvPolynomial.C (-157464:ℤ)=(-157464:MvPolynomial (Fin 10) ℤ) by rw [map_neg,map_ofNat]]
  ring

theorem invariantSign_ne_zero {s : ℤ} (hs : s=1∨s= -1) : s≠0 := by
  rcases hs with rfl|rfl <;> decide

theorem pfaffianDeltaStarInvariantPair (hD : FisherPfaffianDiscriminantInput)
    (h : FisherPfaffianIntegralInvariantsInput) :
    ∃ (s : ℤ) (hs : s=1∨s= -1),
      Nonempty (IntegralInvariantDiscriminant ((pfaffianScaledDiscriminantData hD).scale s (invariantSign_ne_zero hs))) := by
  obtain ⟨c4,c6,s,hs,h⟩ := h
  refine ⟨s,hs,⟨⟨-27*c4,-54*c6,?_⟩⟩⟩
  change MvPolynomial.C s*(MvPolynomial.C (68024448:ℤ)*(pfaffianDiscriminantData hD).polynomial)=_
  rw [pfaffianDiscriminantData_polynomial,invariantPair_clearing,h,map_mul]
  rw [show MvPolynomial.C (68024448:ℤ)=(68024448:MvPolynomial (Fin 50) ℤ) from map_intCast _ _,
    show MvPolynomial.C (54:ℤ)=(54:MvPolynomial (Fin 50) ℤ) from map_intCast _ _]
  ring

end SelmerRank
