import SelmerRank.PfaffianBaseChange
import Mathlib.Data.Finsupp.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators

namespace SelmerRank
variable {L : Type} [Field L]

abbrev PfaffianProjectivePoint (L : Type) [Field L] :=
  Projectivization L (PfaffianCoordinates L)

def pfaffianCoordinatePoint (L : Type) [Field L] : PfaffianProjectivePoint L :=
  Projectivization.mk L (Pi.single 0 1) (pfaffianSingle_ne_zero 0)

theorem effectiveDivisor_eq_single_of_support {ι : Type}
    (D : ι →₀ ℕ) (p : ι) (h : ∀ q∈D.support, q=p) :
    D=Finsupp.single p (D p) := by
  ext q
  by_cases he : q=p
  · subst q
    simp
  · rw [Finsupp.single_eq_of_ne he]
    exact Finsupp.notMem_support_iff.mp fun hq=>he (h q hq)

/-- Once the degree and geometric support of the actual hyperplane
divisor are identified, its multiplicity at the rational coordinate
point is forced to be five. -/
theorem lastPfaffianHyperplaneDivisor_eq_single {F : Type} [Field F] [IsAlgClosed L] [Infinite L]
    (A : AlternatingFive F) (φ : F →+* L) (h : LastPfaffianPattern A)
    (hf : PfaffianFiniteHyperplaneIntersections (A.map φ))
    (hi : PfaffianInfiniteCurve (A.map φ))
    (D : PfaffianProjectivePoint L →₀ ℕ)
    (hD : ∀ q∈D.support, q∈projectiveImage (F:=L) {t | pfaffianCurvePoint (A.map φ) t ∧ t 4=0})
    (hdeg : D.sum (fun _ n=>n)=5) :
    D=Finsupp.single (pfaffianCoordinatePoint L) 5 := by
  let p := pfaffianCoordinatePoint L
  have hsupport (q : PfaffianProjectivePoint L) (hq : q∈D.support) : q=p := by
    have hh := hD q hq
    rw [lastPfaffianPattern_geometric_section A φ h hf hi] at hh
    exact Set.mem_singleton_iff.mp hh
  have he := effectiveDivisor_eq_single_of_support D p hsupport
  have hc : D p=5 := by
    have hh := congrArg (fun X : PfaffianProjectivePoint L →₀ ℕ=>X.sum fun _ n=>n) he
    rw [Finsupp.sum_single_index (by rfl),hdeg] at hh
    exact hh.symm
  rw [he,hc]

end SelmerRank
