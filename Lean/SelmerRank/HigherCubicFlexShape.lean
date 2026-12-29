import SelmerRank.HigherCubicFlexBasis
import SelmerRank.CubicArchStabilizerCard

/-! Polar expansion in a flex basis and a determinant-normalized
change to the short Weierstrass section. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F]
local notation "V" => Fin 3 → F
local notation "M" => Matrix (Fin 3) (Fin 3) F

theorem flex_expansion (a : Fin 10 → F) (h₂ : (2:F) ≠ 0)
    (p b d : V) (hp : cubicValue a p = 0) (hH : cubicHessian a p *ᵥ b = 0)
    (x y z : F) :
    cubicValue a (x • b + y • p + z • d) =
      cubicValue a b*x^3+(cubicGradient a p ⬝ᵥ d)*y^2*z+(cubicGradient a b ⬝ᵥ d)*x^2*z+
      (cubicGradient a d ⬝ᵥ p)*y*z^2+(cubicGradient a d ⬝ᵥ b)*x*z^2+cubicValue a d*z^3 := by
  obtain ⟨h₁,h₂'⟩ := flex_hessian_pair a h₂ p b hH
  have hG (r : F) (v : V) : cubicGradient a (r • v) = r^2 • cubicGradient a v := by
    funext i
    simp only [cubic_gradient_entries]
    fin_cases i <;> simp <;> ring
  have hM (r : F) (v : V) : cubicHessian a (r • v) = r • cubicHessian a v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cubicHessian,ternaryCubicHessianMatrix] <;> ring
  rw [cubic_polar (t:=z),cubic_polar (t:=y),cubic_polar_gradient,hG,hM,hp,
    cubic_value_scale,Matrix.smul_mulVec,cubic_hessian_swap,hH,smul_zero,smul_zero,add_zero,
    add_dotProduct,dotProduct_add,smul_dotProduct,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,dotProduct_smul,h₂',h₁]
  simp only [smul_eq_mul]
  ring

theorem flex_scale_form (C E J L N Q D : F) (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    (hc : C ≠ 0) (he : E ≠ 0) (hd : D ≠ 0) :
    ∃ α β h j A B : F, α*β*D = C ∧
      ∀ x y z : F, let X := x + h*β*z
                   let Y := α*y + j*β*z
                   let Z := β*z
                   C*X^3+E*Y^2*Z+J*X^2*Z+L*Y*Z^2+N*X*Z^2+Q*Z^3 =
                     C*CubicFlex.form A B x y z := by
  let α := -D/E
  have ha : α ≠ 0 := div_ne_zero (neg_ne_zero.mpr hd) he
  let β := C/(α*D)
  let h := -J/(3*C)
  let j := -L/(2*E)
  refine ⟨α,β,h,j,(3*C*h^2+2*J*h+N)*β^2/C,
    (C*h^3+E*j^2+J*h^2+L*j+N*h+Q)*β^3/C,?_,?_⟩
  · unfold β
    rw [mul_comm α, mul_assoc,div_mul_cancel₀ _ (mul_ne_zero ha hd)]
  intro x y z
  have hα : α*E = -D := div_mul_cancel₀ _ he
  have hβ : β*(α*D) = C := div_mul_cancel₀ _ (mul_ne_zero ha hd)
  have hh : h*(3*C) = -J := div_mul_cancel₀ _ (mul_ne_zero h₃ hc)
  have hj : j*(2*E) = -L := div_mul_cancel₀ _ (mul_ne_zero h₂ he)
  dsimp only
  unfold CubicFlex.form
  have hA := mul_div_cancel₀ ((3*C*h^2+2*J*h+N)*β^2) hc
  have hB := mul_div_cancel₀ ((C*h^3+E*j^2+J*h^2+L*j+N*h+Q)*β^3) hc
  linear_combination (α*β*y^2*z)*hα - (y^2*z)*hβ + (β*x^2*z)*hh + (α*β^2*y*z^2)*hj -
    x*z^2*hA-z^3*hB

theorem flex_normal_form [IsAlgClosed F] (a : Fin 10 → F) (h₂ : (2:F) ≠ 0)
    (h₃ : (3:F) ≠ 0) (hs : ∀ x : V, x ≠ 0 → ¬cubicSingular a x) :
    ∃ (g : M) (A B : F), g.det ≠ 0 ∧ ∀ w : V,
      cubicValue a (g *ᵥ w) = g.det * CubicFlex.form A B (w 0) (w 1) (w 2) := by
  obtain ⟨p,b,d,hp,hH,hD,hE,hC⟩ := flex_basis a h₂ hs
  let U := flexColumns b p d
  obtain ⟨α,β,h,j,A,B,hd,he⟩ := flex_scale_form _ _ (cubicGradient a b ⬝ᵥ d)
    (cubicGradient a d ⬝ᵥ p) (cubicGradient a d ⬝ᵥ b) (cubicValue a d) _
    h₂ h₃ hC hE hD
  let T : M := !![1,0,h*β;0,α,j*β;0,0,β]
  have ht : (U*T).det = cubicValue a b := by
    rw [Matrix.det_mul,show T.det = α*β by simp [T,Matrix.det_fin_three],mul_comm]
    exact hd
  refine ⟨U*T,A,B,ht.trans_ne hC,fun w => ?_⟩
  rw [ht,←mulVec_mulVec,show U = flexColumns b p d from rfl,flex_columns_mul,flex_expansion a h₂ p b d hp hH]
  have hw : T *ᵥ w = ![w 0+h*β*w 2,α*w 1+j*β*w 2,β*w 2] := by
    funext i
    fin_cases i <;> simp [T,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  rw [hw]
  exact he _ _ _


end SelmerRank.HigherRecord
