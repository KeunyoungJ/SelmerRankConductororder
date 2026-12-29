import SelmerRank.CorankArithmetic
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- The short Weierstrass equation attached to the pair in the counting space. -/
def shortCurve (p : Pair K) : WeierstrassCurve K := ⟨0,0,0,p.val.1,p.val.2⟩

instance (p : Pair K) : (shortCurve p).IsShortNF := ⟨rfl,rfl,rfl⟩

omit [NumberField K] in
theorem shortCurve_discriminant (p : Pair K) :
    (shortCurve p).Δ = -16*(4*p.val.1^3+27*p.val.2^2) := by
  rw [Δ_of_isShortNF]
  rfl

instance (p : Pair K) : (shortCurve p).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff,isUnit_iff_ne_zero,shortCurve_discriminant]
  exact mul_ne_zero (by norm_num) p.property

theorem shortCurve_j_zero (p : Pair K) : (shortCurve p).j = 0 ↔ p.val.1 = 0 := by
  rw [j_eq_zero_iff,c₄_of_isShortNF]
  norm_num [shortCurve]

theorem shortCurve_j_1728 (p : Pair K) : (shortCurve p).j = 1728 ↔ p.val.2 = 0 := by
  rw [j_of_isShortNF]
  change 6912*p.val.1^3/(4*p.val.1^3+27*p.val.2^2) = 1728 ↔ _
  rw [div_eq_iff p.property]
  constructor
  · intro hp
    have hzero : (1728 : K)*(27*p.val.2^2) = 0 := by linear_combination -hp
    simpa using hzero
  · intro hp
    rw [hp]
    ring

abbrev EllipticEquation (K : Type) [Field K] := {W : WeierstrassCurve K // W.IsElliptic}

/-- Admissible changes of Weierstrass coordinates over K. -/
def equationSetoid (K : Type) [Field K] : Setoid (EllipticEquation K) where
  r W V := ∃ C : VariableChange K, C • W.val = V.val
  iseqv := by
    constructor
    · intro W
      exact ⟨1,one_smul _ _⟩
    · rintro W V ⟨C,hC⟩
      exact ⟨C⁻¹,by rw [← hC,inv_smul_smul]⟩
    · rintro W V U ⟨C,hC⟩ ⟨D,hD⟩
      exact ⟨D*C,by rw [mul_smul,hC,hD]⟩

abbrev EquationClass (K : Type) [Field K] := Quotient (equationSetoid K)

theorem short_equiv_iff (p q : Pair K) :
    (∃ C : VariableChange K, C • shortCurve p = shortCurve q) ↔ (scale K 2).r p q := by
  constructor
  · rintro ⟨C,hC⟩
    have h4 := variableChange_c₄ (shortCurve p) C
    rw [hC,c₄_of_isShortNF,c₄_of_isShortNF,mul_left_comm _ (-48 : K)] at h4
    have h6 := variableChange_c₆ (shortCurve p) C
    rw [hC,c₆_of_isShortNF,c₆_of_isShortNF,mul_left_comm _ (-864 : K)] at h6
    exact ⟨C.u⁻¹,mul_left_cancel₀ (by norm_num) h4,mul_left_cancel₀ (by norm_num) h6⟩
  · rintro ⟨u,h4,h6⟩
    refine ⟨⟨u⁻¹,0,0,0⟩,?_⟩
    ext
    all_goals simp [shortCurve,variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆,h4,h6]

def equationClassOf : IsoClass K → EquationClass K :=
  Quotient.map (fun p => ⟨shortCurve p,inferInstance⟩)
    (fun _ _ hp => (short_equiv_iff _ _).mpr hp)

theorem equationClassOf_bijective : Function.Bijective (@equationClassOf K _ _) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ p =>
      induction y using Quotient.inductionOn with
      | _ q =>
        intro h
        apply Quotient.sound
        exact (short_equiv_iff p q).mp (Quotient.exact h)
  · intro x
    induction x using Quotient.inductionOn with
    | _ W =>
      let : W.val.IsElliptic := W.property
      let : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
      let : Invertible (3 : K) := invertibleOfNonzero (by norm_num)
      obtain ⟨C,hC⟩ := W.val.exists_variableChange_isShortNF
      let : (C • W.val).IsShortNF := hC
      have hΔ := (C • W.val).isUnit_Δ.ne_zero
      rw [Δ_of_isShortNF] at hΔ
      let p : Pair K := ⟨((C • W.val).a₄,(C • W.val).a₆),right_ne_zero_of_mul hΔ⟩
      refine ⟨Quotient.mk _ p,?_⟩
      symm
      apply Quotient.sound
      refine ⟨C,?_⟩
      ext
      all_goals simp [shortCurve,p,a₂_of_isShortNF]

/-- The counting quotient enumerates the Weierstrass isomorphism classes. -/
def equationClassEquiv : IsoClass K ≃ EquationClass K :=
  Equiv.ofBijective equationClassOf equationClassOf_bijective

theorem regularClass_iff_j (p : Pair K) :
    regularClass (Quotient.mk (scale K 2) p) = true ↔
      (shortCurve p).j ≠ 0 ∧ (shortCurve p).j ≠ 1728 := by
  change decide (p.val.1 ≠ 0 ∧ p.val.2 ≠ 0) = true ↔ _
  rw [decide_eq_true_eq]
  exact and_congr (not_congr (shortCurve_j_zero p)).symm (not_congr (shortCurve_j_1728 p)).symm

end SelmerRank
