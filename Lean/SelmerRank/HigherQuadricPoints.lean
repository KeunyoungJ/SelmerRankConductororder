import SelmerRank.HigherLocalModels
import SelmerRank.ShortPointCoordinates

/-! Coordinates of the degree-four section and the inverse map from
its nonzero common zeros. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherSiegel
open HigherLocalModels
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

def quadricPoint : W.toAffine.Point → Fin 4 → F
  | .zero => ![0,0,0,1]
  | .some x y _ => ![1,x,y,x^2]

omit [W.IsShortNF] [W.IsElliptic] in
theorem quadric_point_nonzero (P : W.toAffine.Point) : quadricPoint W P ≠ 0 := by
  cases P with
  | zero => intro h; exact one_ne_zero (congrFun h 3)
  | some x y h => intro h'; exact one_ne_zero (congrFun h' 0)

omit [W.IsShortNF] [W.IsElliptic] in
theorem quadric_point_eq (P Q : W.toAffine.Point) (c : F) (hc : c ≠ 0)
    (h : quadricPoint W P = c • quadricPoint W Q) : P = Q := by
  cases P <;> cases Q
  · rfl
  · exact (hc (by simpa [quadricPoint] using (congrFun h 0).symm)).elim
  · exact ((one_ne_zero : (1:F) ≠ 0) (by simpa [quadricPoint] using congrFun h 0)).elim
  · have he : c = 1 := by simpa [quadricPoint] using (congrFun h 0).symm
    rw [he,one_smul] at h
    have hx := congrFun h 1
    have hy := congrFun h 2
    simp only [quadricPoint,Matrix.cons_val_one,Matrix.cons_val_zero] at hx hy
    congr

theorem quadric_point_formula (A B : F) (v : Fin 4 → F) :
    pointFour (SectionKernel.quadricSection A B) v ↔
      v 0 * v 3 = v 1 ^ 2 ∧ v 2 ^ 2 = v 1 * v 3 + A * v 0 * v 1 + B * v 0^2 := by
  unfold pointFour
  rw [Fin.forall_fin_two]
  simp [quadricTensor,quadricCoordinates,SectionKernel.quadricSection,
    Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linear_combination h₁/2, by linear_combination h₂/2⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linear_combination 2*h₁,by linear_combination 2*h₂⟩

omit [W.IsElliptic] in
theorem quadric_point_mem (P : W.toAffine.Point) :
    pointFour (SectionKernel.quadricSection W.a₄ W.a₆) (quadricPoint W P) := by
  rw [quadric_point_formula]
  cases P with
  | zero => simp [quadricPoint]
  | some x y h =>
    have he := shortPoint_equation W x y h
    simp [quadricPoint,shortRhs] at he ⊢
    linear_combination he

theorem quadric_point_onto (v : Fin 4 → F) (hv : v ≠ 0)
    (h : pointFour (SectionKernel.quadricSection W.a₄ W.a₆) v) :
    ∃ P : W.toAffine.Point, ∃ c : F, c ≠ 0 ∧ v = c • quadricPoint W P := by
  obtain ⟨h₁,h₂⟩ := (quadric_point_formula _ _ _).mp h
  by_cases ha : v 0 = 0
  · have hb : v 1 = 0 := (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp (by rw [←h₁,ha,zero_mul])
    have hc : v 2 = 0 := (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp (by rw [h₂,ha,hb]; simp)
    have hd : v 3 ≠ 0 := by
      intro e
      apply hv
      funext i
      fin_cases i <;> assumption
    refine ⟨0,v 3,hd,?_⟩
    funext i
    fin_cases i <;> simp [quadricPoint,ha,hb,hc]
  · let x := v 1 / v 0
    let y := v 2 / v 0
    have hh : W.toAffine.Nonsingular x y := by
      apply W.toAffine.equation_iff_nonsingular.mp
      rw [Affine.equation_iff]
      simp only [W.a₁_of_isShortNF,W.a₂_of_isShortNF,W.a₃_of_isShortNF,zero_mul,add_zero]
      dsimp only [x,y]
      field_simp
      linear_combination v 0 * h₂ + v 1 * h₁
    refine ⟨.some x y hh,v 0,ha,?_⟩
    funext i
    fin_cases i <;> simp [quadricPoint,x,y] <;> field_simp
    linear_combination h₁

end SelmerRank.HigherSiegel
