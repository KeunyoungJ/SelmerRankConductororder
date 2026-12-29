import SelmerRank.CubicPointCoordinates
import SelmerRank.LocalPolynomialLift

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)

/-- An actual smooth projective zero with an explicit nonzero partial derivative. -/
def cubicSmoothPoint (a : Fin 10 → F) : Prop :=
  ∃ x : Fin 3 → F, x ≠ 0 ∧ eval x (ternaryCubicOfCoeffs a) = 0 ∧
    ∃ i : Fin 3, eval x (pderiv i (ternaryCubicOfCoeffs a)) ≠ 0

theorem localLift_smooth_three (U : MvPolynomial (Fin 3) A)
    (x : Fin 3 → k) (hx : eval x (MvPolynomial.map φ U) = 0)
    (j : Fin 3) (hj : eval x (pderiv j (MvPolynomial.map φ U)) ≠ 0) :
    ∃ b : Fin 3 → A, φ ∘ b = x ∧ eval b U = 0 := by
  choose a ha using fun i => IsLocalRing.residue_surjective (R:=A) (x i)
  let p : Fin 3 → MvPolynomial (Fin 3) A := fun i => if i=j then U else X i
  let y : Fin 3 → A := fun i => if i=j then 0 else a i
  have he (i : Fin 3) : y i - eval a (p i) ∈ localResidueIdeal v 1 := by
    by_cases h : i = j
    · rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff]
      simp only [y,p,h,ite_true,map_sub,map_zero,MvPolynomial.map_eval,
        show φ ∘ a = x from funext ha,hx,sub_self]
    · simp [y,p,h]
  obtain ⟨b,hb,h⟩ := regularPolynomial_local_lift v p a y he (by
    rw [show φ ∘ a = x from funext ha,Matrix.det_fin_three]
    fin_cases j <;> simpa [p] using hj)
  refine ⟨b,?_,by simpa [p,y] using h j⟩
  funext i
  have hi := hb i
  rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero,ha] at hi
  exact hi

theorem cubicSmoothPoint_lift (f : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v)
    (hs : cubicSmoothPoint (φ ∘ f.localIntegralCoeffs v hf)) : f.HasPoint := by
  let U := ternaryCubicOfCoeffs (f.localIntegralCoeffs v hf)
  obtain ⟨x,hx,h0,j,hj⟩ := hs
  have he : MvPolynomial.map φ U = ternaryCubicOfCoeffs (φ ∘ f.localIntegralCoeffs v hf) :=
    ternaryCubicOfCoeffs_map _ _
  obtain ⟨b,hb,h⟩ := localLift_smooth_three v U x (by rwa [he]) j (by rwa [he])
  refine ⟨(LocalIntegers v).subtype ∘ b,?_,?_⟩
  · intro hz
    apply hx
    rw [←hb]
    funext i
    have hi : b i = 0 := Subtype.ext (congrFun hz i)
    simp [hi]
  · have hh := congrArg (LocalIntegers v).subtype h
    rw [MvPolynomial.map_eval,map_zero] at hh
    dsimp only [U] at hh
    rwa [f.localIntegralCoeffs_map v hf] at hh

end SelmerRank
