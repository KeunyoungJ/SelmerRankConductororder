import SelmerRank.HigherWeilGeometricRank

/-! Local points in the two higher representations. The level-four
coordinates are Gram entries, and the level-five coordinates specify
the five alternating matrices by their upper triangles. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherLocalModels
open WeilPairAction
variable {F : Type} [Field F] [CharZero F]

def pointFour (x : Fin 20 → F) (t : Fin 4 → F) : Prop :=
  ∀ i, t ⬝ᵥ (quadricTensor x i *ᵥ t) = 0

def pointFive (x : Fin 50 → F) (t : Fin 5 → F) : Prop :=
  pfaffianCurvePoint (pfaffianCoordinateModel x) t

def solubleFour (x : Fin 20 → F) := ∃ t, t ≠ 0 ∧ pointFour x t

def solubleFive (x : Fin 50 → F) := ∃ t, t ≠ 0 ∧ pointFive x t

omit [CharZero F] in
theorem quadric_transform (x : Fin 20 → F) (g : Mat 2 F) (h : Mat 4 F)
    (t : Fin 4 → F) (ht : pointFour x (h *ᵥ t)) :
    pointFour (quadricVectorTransform x g h) t := by
  intro i
  rw [quadricVectorTransform_tensor,matrixSpanTransform,←mulVec_mulVec,←mulVec_mulVec,
    dotProduct_mulVec,vecMul_transpose,Matrix.sum_mulVec,dotProduct_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.smul_mulVec,dotProduct_smul,ht,smul_zero]

omit [CharZero F] in
theorem quadric_invariant (g : QuadricWeilGroup.GroupFour F) (x : Fin 20 → F)
    (hx : solubleFour x) : solubleFour ((four F).act g x) := by
  obtain ⟨t,ht,hp⟩ := hx
  let u := (four F).inverseLift g
  let h := (four F).quad u
  let z := (four F).quad u⁻¹ *ᵥ t
  have he : h *ᵥ z = t := by
    unfold h z
    rw [mulVec_mulVec,←map_mul,mul_inv_cancel,map_one,one_mulVec]
  refine ⟨z,fun hz => ht (by rw [←he,hz,mulVec_zero]),?_⟩
  exact quadric_transform x ((four F).span u) h z (he.symm ▸ hp)

section Alternating
variable (M : Mat 5 F) (hM : M.transpose = -M)
include hM

omit [CharZero F] in
theorem skew (i j : Fin 5) : M j i = - M i j := congrFun (congrFun hM i) j

theorem skew_diag (i : Fin 5) : M i i = 0 := by
  linear_combination (1/2:F) * skew M hM i i

omit [CharZero F] in
theorem swap12 (i j k l : Fin 5) :
    pfaffianFour M j i k l = -pfaffianFour M i j k l := by
  rw [pfaffianFour,pfaffianFour,skew M hM i j]
  ring

omit [CharZero F] in
theorem swap23 (i j k l : Fin 5) :
    pfaffianFour M i k j l = -pfaffianFour M i j k l := by
  rw [pfaffianFour,pfaffianFour,skew M hM j k]
  ring

omit [CharZero F] in
theorem swap34 (i j k l : Fin 5) :
    pfaffianFour M i j l k = -pfaffianFour M i j k l := by
  rw [pfaffianFour,pfaffianFour,skew M hM k l]
  ring

theorem all_pfaffians (h : pfaffianFour M 0 1 2 3 = 0 ∧ pfaffianFour M 0 1 2 4 = 0 ∧
    pfaffianFour M 0 1 3 4 = 0 ∧ pfaffianFour M 0 2 3 4 = 0 ∧ pfaffianFour M 1 2 3 4 = 0)
    (i j k l : Fin 5) : pfaffianFour M i j k l = 0 := by
  have sorted (a b c d : Fin 5) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
      pfaffianFour M a b c d = 0 := by
    rcases hab.eq_or_lt with e|e
    · subst b
      rw [pfaffianFour,skew_diag M hM]
      ring
    rcases hbc.eq_or_lt with f|f
    · subst c
      rw [pfaffianFour,skew_diag M hM]
      ring
    rcases hcd.eq_or_lt with g|g
    · subst d
      rw [pfaffianFour,skew_diag M hM]
      ring
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
    have he : (a,b,c,d) = (0,1,2,3) ∨ (a,b,c,d) = (0,1,2,4) ∨ (a,b,c,d) = (0,1,3,4) ∨
        (a,b,c,d) = (0,2,3,4) ∨ (a,b,c,d) = (1,2,3,4) := by
      simp only [Prod.mk.injEq]
      omega
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> assumption
  have last (a b c d : Fin 5) (hab : a ≤ b) (hbc : b ≤ c) :
      pfaffianFour M a b c d = 0 := by
    rcases le_total c d with hcd|hcd
    · exact sorted _ _ _ _ hab hbc hcd
    rw [swap34 M hM a b d c,neg_eq_zero]
    rcases le_total b d with hbd|hbd
    · exact sorted _ _ _ _ hab hbd hcd
    rw [swap23 M hM a d b c,neg_eq_zero]
    rcases le_total a d with had|had
    · exact sorted _ _ _ _ had hbd hbc
    rw [swap12 M hM d a b c,neg_eq_zero]
    exact sorted _ _ _ _ had hab hbc
  have middle (a b c d : Fin 5) (hab : a ≤ b) : pfaffianFour M a b c d = 0 := by
    rcases le_total b c with hbc|hbc
    · exact last _ _ _ _ hab hbc
    rw [swap23 M hM a c b d,neg_eq_zero]
    rcases le_total a c with hac|hac
    · exact last _ _ _ _ hac hbc
    rw [swap12 M hM c a b d,neg_eq_zero]
    exact last _ _ _ _ hac hab
  rcases le_total i j with hij|hij
  · exact middle _ _ _ _ hij
  rw [swap12 M hM j i k l,neg_eq_zero]
  exact middle _ _ _ _ hij

omit hM [CharZero F] in
theorem decomposable (h : ∀ i j k l, pfaffianFour M i j k l = 0) :
    ∃ a b : Fin 5 → F, M = vecMulVec a b - vecMulVec b a := by
  by_cases hz : M = 0
  · exact ⟨0,0,by simp [hz]⟩
  have hn : ¬ ∀ i j, M i j = 0 := fun he => hz (Matrix.ext he)
  push Not at hn
  obtain ⟨i,j,hij⟩ := hn
  refine ⟨fun k => M i k,fun k => M j k / M i j,?_⟩
  ext k l
  simp only [Matrix.sub_apply,vecMulVec_apply]
  have he := h i j k l
  unfold pfaffianFour at he
  field_simp
  linear_combination he

omit hM [CharZero F] in
theorem congruence (h : ∀ i j k l, pfaffianFour M i j k l = 0) (g : Mat 5 F)
    (i j k l : Fin 5) : pfaffianFour (g.transpose * M * g) i j k l = 0 := by
  obtain ⟨a,b,he⟩ := decomposable M h
  rw [he,Matrix.mul_sub,Matrix.sub_mul,mul_vecMulVec,mul_vecMulVec,
    vecMulVec_mul,vecMulVec_mul,←vecMul_transpose,←vecMul_transpose]
  simp only [pfaffianFour,Matrix.sub_apply,vecMulVec_apply,Matrix.transpose_transpose]
  ring

end Alternating

omit [CharZero F] in
theorem eval_span (A : AlternatingFive F) (g h : Mat 5 F) (t : Fin 5 → F) :
    pfaffianEvaluation (A.transform h g.transpose) t =
      h.transpose * pfaffianEvaluation A (g *ᵥ t) * h := by
  unfold pfaffianEvaluation
  simp only [matrixSpanTransform_pfaffian,matrixSpanTransform,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,smul_smul,mulVec, dotProduct,Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem pfaffian_transform (x : Fin 50 → F) (g h : Mat 5 F)
    (t : Fin 5 → F) (ht : pointFive x (g *ᵥ t)) :
    pointFive (pfaffianVectorTransform x g h) t := by
  let A := pfaffianCoordinateModel x
  let M := pfaffianEvaluation A (g *ᵥ t)
  have hm : M.transpose = -M := by
    unfold M pfaffianEvaluation
    rw [Matrix.transpose_sum]
    simp_rw [Matrix.transpose_smul,A.property,smul_neg,Finset.sum_neg_distrib]
  have hp := congruence M (all_pfaffians M hm ht) h
  have he : pfaffianCoordinateModel (pfaffianVectorTransform x g h) = A.transform h g.transpose :=
    Subtype.ext (pfaffianVectorTransform_tensor x g h)
  rw [pointFive,he,pfaffianCurvePoint,eval_span]
  exact ⟨hp _ _ _ _,hp _ _ _ _,hp _ _ _ _,hp _ _ _ _,hp _ _ _ _⟩

theorem pfaffian_invariant (g : PfaffianWeilGroup.GroupFive F) (x : Fin 50 → F)
    (hx : solubleFive x) : solubleFive ((five F).act g x) := by
  obtain ⟨t,ht,hp⟩ := hx
  let u := (five F).inverseLift g
  let h := (five F).span u
  let z := (five F).span u⁻¹ *ᵥ t
  have he : h *ᵥ z = t := by
    unfold h z
    rw [mulVec_mulVec,←map_mul,mul_inv_cancel,map_one,one_mulVec]
  refine ⟨z,fun hz => ht (by rw [←he,hz,mulVec_zero]),?_⟩
  exact pfaffian_transform x h ((five F).quad u) z (he.symm ▸ hp)

end SelmerRank.HigherLocalModels
