import SelmerRank.PfaffianProjectiveGeometry
import SelmerRank.CuspData

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {F : Type} [Field F]

def pfaffianIndexPair : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def pfaffianModelCoeff (A : AlternatingFive F) (k : ℕ) : F :=
  let a : Fin 5 := ⟨k/10%5,Nat.mod_lt _ (by decide)⟩
  let ij := pfaffianIndexPair ⟨k%10,Nat.mod_lt _ (by decide)⟩
  A.val a ij.1 ij.2

/-- The coordinate conditions are the actual entries indexed by the
previously certified downset weight table. The pattern index is zero-based. -/
def PfaffianForbiddenPattern (A : AlternatingFive F) (k : Fin 13) : Prop :=
  ∀ n∈cuspData5.forbidden[k.val]?.getD ∅, pfaffianModelCoeff A n=0

theorem pfaffianEntry_zero_of_support (A : AlternatingFive F) (t : PfaffianCoordinates F)
    (i j : Fin 5) (h : ∀ a, t a=0 ∨ A.val a i j=0) :
    pfaffianEvaluation A t i j=0 := by
  unfold pfaffianEvaluation
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  change t a*A.val a i j=0
  exact mul_eq_zero.mpr (h a)

theorem pfaffianCurvePoint_of_row0 (A : AlternatingFive F) (t : PfaffianCoordinates F)
    (h01 : pfaffianEvaluation A t 0 1=0) (h02 : pfaffianEvaluation A t 0 2=0)
    (h03 : pfaffianEvaluation A t 0 3=0) (h04 : pfaffianEvaluation A t 0 4=0)
    (h : pfaffianQuadratic A 1 2 3 4 t=0) : pfaffianCurvePoint A t := by
  rw [pfaffianQuadratic_apply] at h
  simp [pfaffianCurvePoint,pfaffianFour,h01,h02,h03,h04] at h ⊢
  exact h

theorem pfaffianCurvePoint_of_twoRows (A : AlternatingFive F) (t : PfaffianCoordinates F)
    (h01 : pfaffianEvaluation A t 0 1=0) (h02 : pfaffianEvaluation A t 0 2=0)
    (h03 : pfaffianEvaluation A t 0 3=0) (h04 : pfaffianEvaluation A t 0 4=0)
    (h12 : pfaffianEvaluation A t 1 2=0) (h13 : pfaffianEvaluation A t 1 3=0)
    (h14 : pfaffianEvaluation A t 1 4=0) : pfaffianCurvePoint A t := by
  simp [pfaffianCurvePoint,pfaffianFour,h01,h02,h03,h04,h12,h13,h14]

theorem pfaffianCurvePoint_of_topFourZero (A : AlternatingFive F) (t : PfaffianCoordinates F)
    (h01 : pfaffianEvaluation A t 0 1=0) (h02 : pfaffianEvaluation A t 0 2=0)
    (h03 : pfaffianEvaluation A t 0 3=0) (h12 : pfaffianEvaluation A t 1 2=0)
    (h13 : pfaffianEvaluation A t 1 3=0) (h23 : pfaffianEvaluation A t 2 3=0) :
    pfaffianCurvePoint A t := by
  simp [pfaffianCurvePoint,pfaffianFour,h01,h02,h03,h12,h13,h23]

end SelmerRank
