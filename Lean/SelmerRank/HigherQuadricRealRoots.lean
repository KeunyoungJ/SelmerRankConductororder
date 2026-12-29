import SelmerRank.HigherArchWindowInvariant
import SelmerRank.HigherPencilAction

/-! The two outer-root sections of a real soluble fiber with positive
discriminant cannot belong to the same proper orbit. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Matrix
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open QuarticPoint HigherRecord HigherWeilNormalized HigherLocalModels
attribute [local instance] QuadricAdelicAction.action

theorem root_branch_soluble (b : Bool) (z : Fin 2 → ℝ) : solubleFour (rootBranch b z) := by
  refine ⟨![0,0,0,1],fun h => one_ne_zero (congrFun h 3),?_⟩
  intro i
  fin_cases i <;> simp [rootBranch,rootSection,quadricTensor,quadricCoordinates,
    Matrix.mulVec,dotProduct,Fin.sum_univ_four]

theorem root_branch_eval (b : Bool) (z : Fin 2 → ℝ) (x y : ℝ) :
    let u := rootParam b z 1
    (resolvent (rootBranch b z)).eval x y = 16 * (x^4-6*u*x^2*y^2+(-3*u^2-4*z 0)*y^4) := by
  have he : rootParam b z 0 = z 0 := by cases b <;> rfl
  dsimp only
  rw [HigherRecord.resolvent,rootBranch,he,root_resolvent]
  simp [BinaryQuartic.eval]
  ring

theorem root_branch_lower (z : Fin 2 → ℝ) (hz : threeReal (z 0) (z 1))
    (x y : ℝ) : 0 ≤ (resolvent (rootBranch false z)).eval x y := by
  let u := rootParam false z 1
  have hu : u < 0 := (rootParam_inverse false z hz).2.2
  have h : u^3+z 0*u+z 1=0 := (archLeast_graph hz).1
  have e : 4*(z 0)^3+27*(z 1)^2 = -(3*u^2+z 0)^2*(-3*u^2-4*z 0) := by
    rw [show z 1 = -u^3-z 0*u by linarith]
    ring
  have hd : 0 < -3*u^2-4*z 0 := by
    rw [threeReal,e] at hz
    exact pos_of_mul_pos_right (neg_neg_iff_pos.mp (by rwa [neg_mul] at hz)) (sq_nonneg _)
  rw [root_branch_eval]
  change 0 ≤ 16 * (x^4-6*u*x^2*y^2+(-3*u^2-4*z 0)*y^4)
  rw [sub_eq_add_neg,←neg_mul,←neg_mul,←neg_mul]
  have h₁ : 0 ≤ -6*u := by linarith
  exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (by positivity)
    (mul_nonneg (mul_nonneg h₁ (sq_nonneg _)) (sq_nonneg _))) (mul_nonneg hd.le (by positivity)))

theorem root_branch_upper (z : Fin 2 → ℝ) (hz : threeReal (z 0) (z 1)) :
    ∃ x, (resolvent (rootBranch true z)).eval x 1 < 0 := by
  let u := rootParam true z 1
  have hu : 0 < u := (rootParam_inverse true z hz).2.2
  have hd : 0 < 3*u^2+z 0 := (rootParam_inverse true z hz).2.1
  refine ⟨Real.sqrt (3*u),?_⟩
  rw [root_branch_eval]
  change 16 * ((Real.sqrt (3*u))^4-6*u*(Real.sqrt (3*u))^2*1^2+(-3*u^2-4*z 0)*1^4) < 0
  rw [show (Real.sqrt (3*u))^4 = ((Real.sqrt (3*u))^2) ^ 2 by ring,Real.sq_sqrt (by positivity)]
  linarith

theorem root_branch_distinct (z : Fin 2 → ℝ) (hz : threeReal (z 0) (z 1)) :
    ¬ ∃ g : QuadricWeilGroup.GroupFour ℝ, g • rootBranch true z = rootBranch false z := by
  rintro ⟨g,hg⟩
  obtain ⟨x,hx⟩ := root_branch_upper z hz
  have e := pencil_act g (rootBranch true z)
  rw [hg] at e
  rw [←e,BinaryQuartic.projectiveTransform,BinaryQuartic.transform_eval] at hx
  exact hx.not_ge (mul_nonneg (sq_nonneg _) (root_branch_lower z hz _ _))

end SelmerRank.HigherSiegel
