import SelmerRank.AlternatingAction

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F]

def pfaffianEvaluation (A : AlternatingFive F) (t : Fin 5 → F) : Matrix (Fin 5) (Fin 5) F :=
  ∑ i, t i • A.val i

def pfaffianFour (M : Matrix (Fin 5) (Fin 5) F) (i j k l : Fin 5) : F :=
  M i j * M k l - M i k * M j l + M i l * M j k

def pfaffianCurvePoint (A : AlternatingFive F) (t : Fin 5 → F) : Prop :=
  let M := pfaffianEvaluation A t
  pfaffianFour M 0 1 2 3 = 0 ∧ pfaffianFour M 0 1 2 4 = 0 ∧
  pfaffianFour M 0 1 3 4 = 0 ∧ pfaffianFour M 0 2 3 4 = 0 ∧ pfaffianFour M 1 2 3 4 = 0

def lastPfaffianZeroIndices : Finset (Fin 5 × Fin 5 × Fin 5) :=
  {(0,0,1),(0,0,2),(0,0,3),(0,0,4),(0,1,2),(0,1,3),(0,1,4),(0,2,3),
   (1,0,1),(1,0,2),(1,0,3),(1,0,4),(1,1,2),(1,1,3),
   (2,0,1),(2,0,2),(2,0,3),(2,1,2),(3,0,1),(3,0,2)}

def LastPfaffianPattern (A : AlternatingFive F) : Prop :=
  ∀ a i j, (a,i,j) ∈ lastPfaffianZeroIndices → A.val a i j=0

theorem lastPfaffianPattern_eval0 (A : AlternatingFive F) (h : LastPfaffianPattern A)
    (t : Fin 5 → F) (h₅ : t 4=0) :
    pfaffianFour (pfaffianEvaluation A t) 0 1 2 3 =
      (A.val 3 0 3*A.val 3 1 2)*(t 3)^2 := by
  have h0 := h 0 0 1 (by decide)
  have h1 := h 1 0 1 (by decide)
  have h2 := h 2 0 1 (by decide)
  have h3 := h 3 0 1 (by decide)
  have h4 := h 0 0 2 (by decide)
  have h5 := h 1 0 2 (by decide)
  have h6 := h 2 0 2 (by decide)
  have h7 := h 3 0 2 (by decide)
  have h8 := h 0 0 3 (by decide)
  have h9 := h 1 0 3 (by decide)
  have h10 := h 2 0 3 (by decide)
  have h11 := h 0 1 2 (by decide)
  have h12 := h 1 1 2 (by decide)
  have h13 := h 2 1 2 (by decide)
  simp [pfaffianFour,pfaffianEvaluation,Fin.sum_univ_succ,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,h₅,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13]
  ring

theorem lastPfaffianPattern_eval1 (A : AlternatingFive F) (h : LastPfaffianPattern A)
    (t : Fin 5 → F) (h₅ : t 4=0) (h₄ : t 3=0) :
    pfaffianFour (pfaffianEvaluation A t) 0 1 3 4 =
      (A.val 2 0 4*A.val 2 1 3)*(t 2)^2 := by
  have h0 := h 0 0 1 (by decide)
  have h1 := h 1 0 1 (by decide)
  have h2 := h 2 0 1 (by decide)
  have h3 := h 0 0 3 (by decide)
  have h4 := h 1 0 3 (by decide)
  have h5 := h 2 0 3 (by decide)
  have h6 := h 0 0 4 (by decide)
  have h7 := h 1 0 4 (by decide)
  have h8 := h 0 1 3 (by decide)
  have h9 := h 1 1 3 (by decide)
  simp [pfaffianFour,pfaffianEvaluation,Fin.sum_univ_succ,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,h₅,h₄,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  ring

theorem lastPfaffianPattern_eval2 (A : AlternatingFive F) (h : LastPfaffianPattern A)
    (t : Fin 5 → F) (h₅ : t 4=0) (h₄ : t 3=0) (h₃ : t 2=0) :
    pfaffianFour (pfaffianEvaluation A t) 1 2 3 4 =
      (A.val 1 1 4*A.val 1 2 3)*(t 1)^2 := by
  have h0 := h 0 1 2 (by decide)
  have h1 := h 1 1 2 (by decide)
  have h2 := h 0 1 3 (by decide)
  have h3 := h 1 1 3 (by decide)
  have h4 := h 0 1 4 (by decide)
  have h5 := h 0 2 3 (by decide)
  simp [pfaffianFour,pfaffianEvaluation,Fin.sum_univ_succ,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,h₅,h₄,h₃,h0,h1,h2,h3,h4,h5]
  ring

theorem lastPfaffianPattern_point (A : AlternatingFive F) (h : LastPfaffianPattern A) :
    pfaffianCurvePoint A (Pi.single (0:Fin 5) 1) := by
  have he : pfaffianEvaluation A (Pi.single (0:Fin 5) 1) = A.val 0 := by
    unfold pfaffianEvaluation
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have h0 := h 0 0 1 (by decide)
  have h1 := h 0 0 2 (by decide)
  have h2 := h 0 0 3 (by decide)
  have h3 := h 0 0 4 (by decide)
  have h4 := h 0 1 2 (by decide)
  have h5 := h 0 1 3 (by decide)
  have h6 := h 0 1 4 (by decide)
  have h7 := h 0 2 3 (by decide)
  simp [pfaffianCurvePoint,he,pfaffianFour,h0,h1,h2,h3,h4,h5,h6,h7]

/-- On the nondegenerate last forbidden pattern the section t₅=0 is
supported at [1:0:0:0:0]. The indicated nonvanishing conditions are
separate geometric consequences of the genus-one hypothesis. -/
theorem lastPfaffianPattern_hyperplane (A : AlternatingFive F) (h : LastPfaffianPattern A)
    (hd : A.val 3 0 3*A.val 3 1 2 ≠ 0)
    (hc : A.val 2 0 4*A.val 2 1 3 ≠ 0)
    (hb : A.val 1 1 4*A.val 1 2 3 ≠ 0)
    (t : Fin 5 → F) (ht : pfaffianCurvePoint A t) (h₅ : t 4=0) :
    t 3=0 ∧ t 2=0 ∧ t 1=0 := by
  have he₄ := ht.1
  rw [lastPfaffianPattern_eval0 A h t h₅] at he₄
  have h₄ := (sq_eq_zero_iff.mp (mul_eq_zero.mp he₄ |>.resolve_left hd))
  have he₃ := ht.2.2.1
  rw [lastPfaffianPattern_eval1 A h t h₅ h₄] at he₃
  have h₃ := (sq_eq_zero_iff.mp (mul_eq_zero.mp he₃ |>.resolve_left hc))
  have he₂ := ht.2.2.2.2
  rw [lastPfaffianPattern_eval2 A h t h₅ h₄ h₃] at he₂
  exact ⟨h₄,h₃,sq_eq_zero_iff.mp (mul_eq_zero.mp he₂ |>.resolve_left hb)⟩

end SelmerRank
