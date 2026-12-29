import SelmerRank.HigherLocalModels
import SelmerRank.PfaffianBaseChange
import SelmerRank.ShortPointCoordinates

/-! Coordinates of the degree-five section and the inverse map from
its nonzero Pfaffian zeros. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherSiegel
open HigherLocalModels
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

def pfaffianPoint : W.toAffine.Point → Fin 5 → F
  | .zero => ![0,0,0,0,1]
  | .some x y _ => ![1,x,y,x^2,x*y]

omit [W.IsShortNF] [W.IsElliptic] in
theorem pfaffian_point_nonzero (P : W.toAffine.Point) : pfaffianPoint W P ≠ 0 := by
  cases P with
  | zero => intro h; exact one_ne_zero (congrFun h 4)
  | some x y h => intro h'; exact one_ne_zero (congrFun h' 0)

omit [W.IsShortNF] [W.IsElliptic] in
theorem pfaffian_point_eq (P Q : W.toAffine.Point) (c : F) (hc : c ≠ 0)
    (h : pfaffianPoint W P = c • pfaffianPoint W Q) : P = Q := by
  cases P <;> cases Q
  · rfl
  · exact (hc (by simpa [pfaffianPoint] using (congrFun h 0).symm)).elim
  · exact ((one_ne_zero : (1:F) ≠ 0) (by simpa [pfaffianPoint] using congrFun h 0)).elim
  · have he : c = 1 := by simpa [pfaffianPoint] using (congrFun h 0).symm
    rw [he,one_smul] at h
    have hx := congrFun h 1
    have hy := congrFun h 2
    simp only [pfaffianPoint,Matrix.cons_val_one,Matrix.cons_val_zero] at hx hy
    congr

omit [CharZero F] in
theorem pfaffian_point_formula (A B : F) (v : Fin 5 → F) :
    pointFive (SectionKernel.pfaffianSection A B) v ↔
      (B*v 0 + A*v 1)*v 1 - v 4*v 2 + v 3^2 = 0 ∧
      v 4*v 1 = v 2*v 3 ∧
      v 2^2 = v 1*v 3 + A*v 0*v 1 + B*v 0^2 ∧
      v 0*v 4 = v 1*v 2 ∧ v 0*v 3 = v 1^2 := by
  simp [pointFive,pfaffianCurvePoint,pfaffianFour,pfaffianEvaluation,pfaffianCoordinateModel,
    pfaffianCoordinateMatrices,pfaffianCoordinateEntry,SectionKernel.pfaffianSection,
    Matrix.sum_apply,Fin.sum_univ_five]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨by linear_combination h₁, by linear_combination -h₂, by linear_combination h₃,
      by linear_combination h₄,by linear_combination h₅⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨by linear_combination h₁, by linear_combination -h₂, by linear_combination h₃,
      by linear_combination h₄,by linear_combination h₅⟩

omit [W.IsElliptic] [CharZero F] in
theorem pfaffian_point_mem (P : W.toAffine.Point) :
    pointFive (SectionKernel.pfaffianSection W.a₄ W.a₆) (pfaffianPoint W P) := by
  rw [pfaffian_point_formula]
  cases P with
  | zero => simp [pfaffianPoint]
  | some x y h =>
    have he := shortPoint_equation W x y h
    simp [pfaffianPoint,shortRhs] at he ⊢
    exact ⟨by linear_combination -x*he,by ring,by linear_combination he⟩

omit [CharZero F] in
theorem pfaffian_point_onto (v : Fin 5 → F) (hv : v ≠ 0)
    (h : pointFive (SectionKernel.pfaffianSection W.a₄ W.a₆) v) :
    ∃ P : W.toAffine.Point, ∃ c : F, c ≠ 0 ∧ v = c • pfaffianPoint W P := by
  obtain ⟨h₀,_,h₂,h₃,h₁⟩ := (pfaffian_point_formula _ _ _).mp h
  by_cases ha : v 0 = 0
  · have hb : v 1 = 0 := (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp (by rw [←h₁,ha,zero_mul])
    have hc : v 2 = 0 := (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp (by rw [h₂,ha,hb]; simp)
    have hd : v 3 = 0 := (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp (by simpa [ha,hb,hc] using h₀)
    have he : v 4 ≠ 0 := by
      intro e
      apply hv
      funext i
      fin_cases i <;> assumption
    refine ⟨0,v 4,he,?_⟩
    funext i
    fin_cases i <;> simp [pfaffianPoint,ha,hb,hc,hd]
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
    fin_cases i <;> simp [pfaffianPoint,x,y] <;> field_simp
    · linear_combination h₁
    · linear_combination h₃


omit [CharZero F] in
theorem pfaffian_point_map {E : Type} [Field E] (φ : F →+* E) (x : Fin 50 → F) (u : Fin 5 → F) :
    pointFive (φ ∘ x) (φ ∘ u) ↔ pointFive x u := by
  have he : pfaffianCoordinateModel (φ ∘ x) = (pfaffianCoordinateModel x).map φ := by
    apply Subtype.ext
    funext i
    exact pfaffianCoordinateMatrices_map x φ i
  rw [pointFive,he]
  exact pfaffianCurvePoint_map_iff _ _ _

end SelmerRank.HigherSiegel
