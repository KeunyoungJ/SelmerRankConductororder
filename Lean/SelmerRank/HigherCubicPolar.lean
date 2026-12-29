import SelmerRank.CubicResidueSplit

/-! Polarization of the ternary cubic and the relation between singular
points and the Hessian. The identities are valid in positive characteristic. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank.HigherRecord
variable {k : Type} [Field k]
local notation "V" => Fin 3 → k

def cubicValue (a : Fin 10 → k) (x : V) := eval x (ternaryCubicOfCoeffs a)
def cubicGradient (a : Fin 10 → k) (x : V) (i : Fin 3) :=
  eval x (pderiv i (ternaryCubicOfCoeffs a))
def cubicHessian (a : Fin 10 → k) (x : V) := ternaryCubicHessianMatrix a (x 0) (x 1) (x 2)
def cubicSingular (a : Fin 10 → k) (x : V) :=
  cubicValue a x = 0 ∧ cubicGradient a x = 0

theorem cubic_gradient (a : Fin 10 → k) (x : V) :
    cubicGradient a x = ternaryCubicDerivatives a *ᵥ
      ![x 0^2,x 0*x 1,x 0*x 2,x 1^2,x 1*x 2,x 2^2] := by
  funext i
  exact (congrArg (fun y => eval y (pderiv i (ternaryCubicOfCoeffs a)))
    (show x = ![x 0,x 1,x 2] by funext j; fin_cases j <;> rfl)).trans
      (ternaryCubicDerivatives_eval a i _ _ _)

theorem cubic_gradient_entries (a : Fin 10 → k) (x : V) :
    cubicGradient a x = ![
      3*a 0*x 0^2+2*a 1*(x 0*x 1)+2*a 2*(x 0*x 2)+a 3*x 1^2+a 4*(x 1*x 2)+a 5*x 2^2,
      a 1*x 0^2+2*a 3*(x 0*x 1)+a 4*(x 0*x 2)+3*a 6*x 1^2+2*a 7*(x 1*x 2)+a 8*x 2^2,
      a 2*x 0^2+a 4*(x 0*x 1)+2*a 5*(x 0*x 2)+a 7*x 1^2+2*a 8*(x 1*x 2)+3*a 9*x 2^2] := by
  funext i
  rw [cubic_gradient]
  fin_cases i <;> simp [ternaryCubicDerivatives,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,add_assoc]

theorem cubic_value (a : Fin 10 → k) (x : V) :
    cubicValue a x = a 0*x 0^3+a 1*x 0^2*x 1+a 2*x 0^2*x 2+a 3*x 0*x 1^2+
      a 4*x 0*x 1*x 2+a 5*x 0*x 2^2+a 6*x 1^3+a 7*x 1^2*x 2+a 8*x 1*x 2^2+a 9*x 2^3 := by
  exact (congrArg (fun y => eval y (ternaryCubicOfCoeffs a))
    (show x = ![x 0,x 1,x 2] by funext j; fin_cases j <;> rfl)).trans
      (ternaryCubic_eval a _ _ _)

theorem cubic_polar (a : Fin 10 → k) (x y : V) (t : k) :
    cubicValue a (x+t • y) = cubicValue a x + t*(cubicGradient a x ⬝ᵥ y) +
      t^2*(cubicGradient a y ⬝ᵥ x)+t^3*cubicValue a y := by
  simp only [cubic_value,cubic_gradient,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp [ternaryCubicDerivatives,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  ring

theorem cubic_polar_gradient (a : Fin 10 → k) (x y : V) (t : k) :
    cubicGradient a (x+t • y) = cubicGradient a x + t • (cubicHessian a x *ᵥ y) +
      t^2 • cubicGradient a y := by
  funext i
  simp only [cubic_gradient_entries]
  fin_cases i <;> simp [cubicHessian,ternaryCubicHessianMatrix,
    dotProduct,Fin.sum_univ_succ,
    Pi.smul_apply,smul_eq_mul] <;> ring

theorem cubic_hessian_swap (a : Fin 10 → k) (x y : V) :
    cubicHessian a x *ᵥ y = cubicHessian a y *ᵥ x := by
  funext i
  fin_cases i <;> simp [cubicHessian,ternaryCubicHessianMatrix,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ] <;> ring

theorem cubic_hessian_self (a : Fin 10 → k) (x : V) :
    cubicHessian a x *ᵥ x = (2:k) • cubicGradient a x := by
  funext i
  simp only [cubic_gradient_entries]
  fin_cases i <;> simp [cubicHessian,ternaryCubicHessianMatrix,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.of_apply,
    Pi.smul_apply,smul_eq_mul] <;> ring

theorem cubic_hessian_symm (a : Fin 10 → k) (x : V) :
    (cubicHessian a x).transpose = cubicHessian a x := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem cubic_singular_line (a : Fin 10 → k) (x y : V) (hx : cubicSingular a x)
    (hy : cubicSingular a y) (t : k) : cubicValue a (x+t • y) = 0 := by
  rw [cubic_polar,hx.1,hx.2,hy.1,hy.2]
  simp

theorem cubic_value_map {L : Type} [Field L] (φ : k →+* L) (a : Fin 10 → k) (x : V) :
    cubicValue (φ ∘ a) (φ ∘ x) = φ (cubicValue a x) := by
  simp [cubic_value]

theorem cubic_gradient_map {L : Type} [Field L] (φ : k →+* L) (a : Fin 10 → k) (x : V) :
    cubicGradient (φ ∘ a) (φ ∘ x) = φ ∘ cubicGradient a x := by
  funext i
  simp only [cubic_gradient_entries]
  fin_cases i <;> simp [map_ofNat]

theorem cubic_hessian_map {L : Type} [Field L] (φ : k →+* L) (a : Fin 10 → k) (x : V) :
    cubicHessian (φ ∘ a) (φ ∘ x) = (cubicHessian a x).map φ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cubicHessian,ternaryCubicHessianMatrix,map_ofNat]

theorem cubic_value_scale (a : Fin 10 → k) (x : V) (c : k) :
    cubicValue a (c • x) = c^3*cubicValue a x := by
  simp [cubic_value]
  ring

theorem cubic_hessian_zero (a : Fin 10 → k) (x : V)
    (h₂ : (2:k) ≠ 0) (hs : cubicSingular a x) (hn : ¬ cubicSmoothPoint a) :
    cubicHessian a x = 0 := by
  have hd (y : V) : cubicGradient a y ⬝ᵥ x = 0 := by
    by_contra h
    let t := -cubicValue a y / (cubicGradient a y ⬝ᵥ x)
    let z := y + t • x
    have hz : cubicValue a z = 0 := by
      rw [cubic_polar,hs.1,hs.2,zero_dotProduct,mul_zero,mul_zero,add_zero,add_zero,
        show t * (cubicGradient a y ⬝ᵥ x) = -cubicValue a y from div_mul_cancel₀ _ h,add_neg_cancel]
    have hh : cubicGradient a z ⬝ᵥ x ≠ 0 := by
      rw [cubic_polar_gradient,hs.2,smul_zero,add_zero,add_dotProduct,smul_dotProduct,
        cubic_hessian_swap,dotProduct_comm (cubicHessian a x *ᵥ y) x,
        ←Matrix.dotProduct_transpose_mulVec,cubic_hessian_symm,cubic_hessian_self,hs.2,
        smul_zero,dotProduct_zero,smul_zero,add_zero]
      exact h
    have he : cubicGradient a z ≠ 0 := fun e => hh (by rw [e,zero_dotProduct])
    have hne : z ≠ 0 := fun e => he (by rw [e]; simp [cubic_gradient_entries])
    exact hn ⟨z,hne,hz,Function.ne_iff.mp he⟩
  have he (y : V) : (cubicHessian a x *ᵥ y) ⬝ᵥ y = 0 := by
    rw [cubic_hessian_swap,dotProduct_comm,←Matrix.dotProduct_transpose_mulVec,cubic_hessian_symm,
      cubic_hessian_self,dotProduct_smul,dotProduct_comm x,hd,smul_zero]
  ext i j
  let u : V := Pi.single i 1
  let v : V := Pi.single j 1
  have hh := he (u+v)
  rw [Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,he,he,zero_add,add_zero,
    dotProduct_comm (cubicHessian a x *ᵥ u) v,←Matrix.dotProduct_transpose_mulVec,
    cubic_hessian_symm,dotProduct_comm (cubicHessian a x *ᵥ v),←two_mul] at hh
  simpa [u,v] using (mul_eq_zero.mp hh).resolve_left h₂


theorem cubic_hessian_proportional [Infinite k] (a : Fin 10 → k) (c : k)
    (h : ∀ x, (cubicHessian a x).det = c * cubicValue a x) :
    ternaryCubicHessianCoeffs a = fun i => c*a i := by
  have he : ternaryCubicOfCoeffs (ternaryCubicHessianCoeffs a) =
      C c * ternaryCubicOfCoeffs a := by
    apply MvPolynomial.funext
    intro w
    rw [show w = ![w 0,w 1,w 2] by funext i; fin_cases i <;> rfl,
      ternaryCubicHessianCoeffs_eq,map_mul,eval_C]
    exact h ![w 0,w 1,w 2]
  funext i
  rw [←ternaryCubicOfCoeffs_coeff (ternaryCubicHessianCoeffs a) i,he,
    coeff_C_mul,ternaryCubicOfCoeffs_coeff]

theorem cubic_rational_singular (a : Fin 10 → k) (x : V)
    (h₂ : (2:k) ≠ 0) (hx : x ≠ 0) (hs : cubicSingular a x) (hn : ¬ cubicSmoothPoint a) :
    ternaryCubicHessianCoeffs a = 0 := by
  let φ := algebraMap k (AlgebraicClosure k)
  have hi : φ ∘ x ≠ 0 := fun e => hx (funext fun i =>
    φ.injective ((congrFun e i).trans (map_zero φ).symm))
  have he := cubic_hessian_proportional (φ ∘ a) 0 (fun y => by
    rw [zero_mul]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    exact ⟨φ ∘ x,hi,by rw [cubic_hessian_swap,cubic_hessian_map,
      cubic_hessian_zero a x h₂ hs hn,Matrix.map_zero,zero_mulVec]; exact map_zero _⟩)
  funext i
  apply φ.injective
  rw [show φ (ternaryCubicHessianCoeffs a i) = ternaryCubicHessianCoeffs (φ ∘ a) i from
    (congrFun (ternaryCubicHessianCoeffs_map a φ) i).symm]
  simp [he]


theorem cubic_three_singular [Infinite k] (a : Fin 10 → k) (x y z : V)
    (hx : cubicSingular a x) (hy : cubicSingular a y) (hz : cubicSingular a z)
    (hd : (Matrix.of (fun i j => ![x,y,z] j i) : Matrix (Fin 3) (Fin 3) k).det ≠ 0) :
    cubicSplitLinear a := by
  let M : Matrix (Fin 3) (Fin 3) k := Matrix.of fun i j => ![x,y,z] j i
  let c := (cubicHessian a x *ᵥ y) ⬝ᵥ z
  have h (u : V) : cubicValue a (M *ᵥ u) = c*u 0*u 1*u 2 := by
    have he : M *ᵥ u = u 0 • x + u 1 • y + u 2 • z := by
      funext i
      simp [M,Matrix.mulVec,dotProduct,Fin.sum_univ_three,mul_comm]
    have hg (t : k) (v : V) : cubicGradient a (t • v) = t^2 • cubicGradient a v := by
      funext i
      simp only [cubic_gradient_entries]
      fin_cases i <;> simp <;> ring
    have hxy : cubicValue a (u 0 • x + u 1 • y) = 0 := by
      rw [cubic_polar (t:=u 1),hy.1,hy.2,cubic_value_scale,hx.1,hg,hx.2]
      simp
    have hh (t : k) (v : V) : cubicHessian a (t • v) = t • cubicHessian a v := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [cubicHessian,ternaryCubicHessianMatrix] <;> ring
    rw [he,cubic_polar,hxy,hz.1,hz.2,cubic_polar_gradient,hg _,hh,hx.2,hy.2,
      smul_zero,smul_zero,zero_add,add_zero,zero_dotProduct,mul_zero,mul_zero,
      add_zero,add_zero,zero_add,Matrix.smul_mulVec,smul_dotProduct,smul_dotProduct]
    unfold c
    simp only [smul_eq_mul]
    ring
  let D := M⁻¹
  let B : Matrix (Fin 3) (Fin 3) k := Matrix.of fun i j => if i = 0 then c*D i j else D i j
  refine ⟨B,?_⟩
  apply MvPolynomial.funext
  intro w
  have hw : M *ᵥ (D *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec,show D = M⁻¹ from rfl,Matrix.mul_nonsing_inv M
      (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec]
  change cubicValue a w = _
  rw [←hw,h,hw]
  simp [matrixLinearForms,B,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring_nf
  simp


end SelmerRank.HigherRecord
