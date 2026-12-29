import SelmerRank.HigherCubicPolar

/-! A ternary cubic independent of one coordinate splits into linear
forms over the algebraic closure, including the binary degeneracies. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix Polynomial Module
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k : Type} [Field k] [IsAlgClosed k]

theorem cubic_binary_quadratic (a b c : k) :
    ∃ u v r s : k, ∀ x y : k, a*x^2+b*x*y+c*y^2 = (u*x+v*y)*(r*x+s*y) := by
  by_cases ha : a = 0
  · exact ⟨0,1,b,c,by intros; rw [ha]; ring⟩
  let p := Polynomial.C a * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hp : p.degree ≠ 0 := by
    have h : p.coeff 2 ≠ 0 := by simp [p,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ha]
    exact fun e => h (coeff_eq_zero_of_degree_lt (by rw [e]; norm_num))
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p hp
  simp [IsRoot,p] at ht
  refine ⟨1,-t,a,b+a*t,fun x y => ?_⟩
  linear_combination y^2*ht

theorem cubic_binary (a b c d : k) :
    ∃ u v r s m n : k, ∀ x y : k,
      a*x^3+b*x^2*y+c*x*y^2+d*y^3 = (u*x+v*y)*(r*x+s*y)*(m*x+n*y) := by
  by_cases ha : a = 0
  · obtain ⟨u,v,r,s,h⟩ := cubic_binary_quadratic b c d
    refine ⟨u,v,r,s,0,1,fun x y => ?_⟩
    rw [ha,←h]
    ring
  let p := Polynomial.C a * Polynomial.X^3 + Polynomial.C b * Polynomial.X^2 +
    Polynomial.C c * Polynomial.X + Polynomial.C d
  have hp : p.degree ≠ 0 := by
    have h : p.coeff 3 ≠ 0 := by simp [p,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ha]
    exact fun e => h (coeff_eq_zero_of_degree_lt (by rw [e]; norm_num))
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p hp
  simp [IsRoot,p] at ht
  obtain ⟨u,v,r,s,h⟩ := cubic_binary_quadratic a (b+a*t) (c+b*t+a*t^2)
  refine ⟨u,v,r,s,1,-t,fun x y => ?_⟩
  rw [←h]
  linear_combination y^3*ht

theorem cubic_cone_split [Infinite k] (a : Fin 10 → k) (x : Fin 3 → k)
    (hx : x ≠ 0) (hs : cubicSingular a x) (hH : cubicHessian a x = 0)
    (h₂ : (2:k) ≠ 0) : cubicSplitLinear a := by
  have h0 : LinearIndependent k ![x] := (linearIndependent_subsingleton_index_iff _).mpr (by
    intro i
    fin_cases i
    exact hx)
  obtain ⟨y,hy⟩ := exists_linearIndependent_snoc_of_lt_finrank h0 (show 1 < finrank k (Fin 3 → k) by simp)
  obtain ⟨z,hz⟩ := exists_linearIndependent_snoc_of_lt_finrank hy (show 2 < finrank k (Fin 3 → k) by simp)
  let M : Matrix (Fin 3) (Fin 3) k := Matrix.of fun i j =>
    (Fin.snoc (α:=fun _ => Fin 3 → k) (Fin.snoc ![x] y) z j) i
  have hd : M.det ≠ 0 := by
    rw [←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,←Matrix.linearIndependent_col_iff_isUnit]
    exact hz
  have hxy (w : Fin 3 → k) : cubicGradient a w ⬝ᵥ x = 0 := by
    have he : (2:k) • (cubicGradient a w ⬝ᵥ x) = 0 := by
      rw [←smul_dotProduct,←cubic_hessian_self,dotProduct_comm,←Matrix.dotProduct_transpose_mulVec,
        cubic_hessian_symm,cubic_hessian_swap,hH,zero_mulVec,dotProduct_zero]
    exact (smul_eq_zero.mp he).resolve_left h₂
  obtain ⟨u,v,r,s,m,n,h⟩ := cubic_binary (cubicValue a y) (cubicGradient a y ⬝ᵥ z)
    (cubicGradient a z ⬝ᵥ y) (cubicValue a z)
  have he (w : Fin 3 → k) :
      cubicValue a (M *ᵥ w) = (u*w 1+v*w 2)*(r*w 1+s*w 2)*(m*w 1+n*w 2) := by
    have hw : M *ᵥ w = (w 1 • y + w 2 • z) + w 0 • x := by
      funext i
      simp [M,Matrix.mulVec,dotProduct,Fin.sum_univ_three,mul_comm,add_comm,add_assoc]
    rw [hw,cubic_polar (t:=w 0),hxy,hs.1,hs.2,cubic_polar (t:=w 2),cubic_value_scale,←h,
      show cubicGradient a (w 1 • y) = (w 1)^2 • cubicGradient a y from by
        funext i
        simp only [cubic_gradient_entries]
        fin_cases i <;> simp <;> ring]
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,zero_dotProduct]
    ring
  let D := M⁻¹
  let B : Matrix (Fin 3) (Fin 3) k := Matrix.of fun i j =>
    ![u,r,m] i * D 1 j + ![v,s,n] i * D 2 j
  refine ⟨B,?_⟩
  apply MvPolynomial.funext
  intro w
  have hw : M *ᵥ (D *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec,show D = M⁻¹ from rfl,Matrix.mul_nonsing_inv M
      (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec]
  change cubicValue a w = _
  rw [←hw,he,hw]
  simp [matrixLinearForms,B,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring


end SelmerRank.HigherRecord
