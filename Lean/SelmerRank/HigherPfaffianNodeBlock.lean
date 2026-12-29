import SelmerRank.HigherPfaffianNodePivot
import Mathlib.LinearAlgebra.CrossProduct

/-! The two mixed columns of the discriminant matrix at a marked point. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical Matrix
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

local notation "T" => Fin 3

def nodeLower (A : M) : T → F := ![A 3 4,-A 2 4,A 2 3]
def nodeTop (A : M) : T → F := ![A 0 2,A 0 3,A 0 4]
def nodeBottom (A : M) : T → F := ![A 1 2,A 1 3,A 1 4]
def nodeEmbed (z : T → F) : N → F := ![0,0,z 0,z 1,z 2]
def nodeDerivative (x : Fin 50 → F) (i j : N) : N → F :=
  fun r => pfaffianDerivativeCoefficient x r i j

theorem node_lower_zero (x : Fin 50 → F) (i : N) (h : pivotRow x i = 0) :
    nodeLower (pfaffianCoordinateMatrices x i) = 0 := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  funext j
  fin_cases j <;> simp [nodeLower,show pfaffianCoordinateMatrices x i 2 3 = 0 from h₀,
    show pfaffianCoordinateMatrices x i 2 4 = 0 from h₁,show pfaffianCoordinateMatrices x i 3 4 = 0 from h₂]

theorem node_derivative_first (x : Fin 50 → F) (a : F)
    (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a) (i : N) :
    nodeDerivative x i 0 = a • nodeEmbed (nodeLower (pfaffianCoordinateMatrices x i)) := by
  funext j
  rw [nodeDerivative,pivot_derivative x a hM]
  fin_cases j <;> simp [nodeEmbed,nodeLower,pivotRow]

theorem node_derivative_polar (x : Fin 50 → F) (i j : N) :
    nodeDerivative x i j = polarVector (pfaffianCoordinateMatrices x j) (pfaffianCoordinateMatrices x i) := by
  funext k
  rw [←coordinate_eval,polar_row]
  simp [nodeDerivative,Pi.single_apply,mul_ite]

theorem node_lower_polar (A B : M) (hA : nodeLower A = 0) (hB : nodeLower B = 0) :
    polarVector A B =
      nodeEmbed (-(nodeTop A ⨯₃ nodeBottom B + nodeTop B ⨯₃ nodeBottom A)) := by
  have hz (C : M) (hc : nodeLower C = 0) : C 2 3 = 0 ∧ C 2 4 = 0 ∧ C 3 4 = 0 :=
    ⟨congrFun hc 2,neg_eq_zero.mp (congrFun hc 1),congrFun hc 0⟩
  obtain ⟨a,b,c⟩ := hz A hA
  obtain ⟨d,e,f⟩ := hz B hB
  funext i
  fin_cases i <;> norm_num [polarVector,signedVector,Fin.succAbove,Matrix.add_apply,
    nodeEmbed,cross_apply,nodeTop,nodeBottom,a,b,c,d,e,f] <;> ring


theorem node_lower_contraction (x : Fin 50 → F) (j : N) (u v : T → F) :
    nodeEmbed u ⬝ᵥ (pfaffianCoordinateMatrices x j *ᵥ nodeEmbed v) =
      -(v ⬝ᵥ (u ⨯₃ nodeLower (pfaffianCoordinateMatrices x j))) := by
  simp only [dotProduct,mulVec,Fin.sum_univ_five,Fin.sum_univ_three,nodeEmbed,cross_apply,nodeLower,
    pfaffianCoordinateMatrices]
  simp
  ring

theorem node_omega_contraction (x : Fin 50 → F) (l : Fin 10) (r s : N) :
    let b := pfaffianOmegaComplement l
    pfaffianOmegaOrderedCoefficient x l r s =
      (b.2.2.2:F) * (nodeDerivative x b.1 r ⬝ᵥ
        (pfaffianCoordinateMatrices x b.2.1 *ᵥ nodeDerivative x b.2.2.1 s)) := by
  intro b
  simp only [pfaffianOmegaOrderedCoefficient,nodeDerivative,dotProduct,mulVec,Finset.mul_sum,mul_assoc]
  rfl

def nodePair (x : Fin 50 → F) (i j : N) : F :=
  let A := nodeTop (pfaffianCoordinateMatrices x i)
  let B := nodeBottom (pfaffianCoordinateMatrices x j)
  let X := nodeLower (pfaffianCoordinateMatrices x 1)
  let Y := nodeLower (pfaffianCoordinateMatrices x 2)
  (A ⬝ᵥ X) * (B ⬝ᵥ Y) - (A ⬝ᵥ Y) * (B ⬝ᵥ X)

theorem node_mixed_contraction (x : Fin 50 → F) (a : F)
    (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a) (i j : N)
    (hi : pivotRow x i = 0) (hj : pivotRow x j = 0) :
    nodeDerivative x 1 0 ⬝ᵥ (pfaffianCoordinateMatrices x 2 *ᵥ nodeDerivative x i j) =
      a * (nodePair x i j + nodePair x j i) := by
  rw [node_derivative_first x a hM,node_derivative_polar,
    node_lower_polar _ _ (node_lower_zero x j hj) (node_lower_zero x i hi),
    smul_dotProduct,node_lower_contraction,neg_dotProduct,neg_neg,add_dotProduct,
    cross_dot_cross,cross_dot_cross]
  rw [smul_eq_mul,add_comm]
  rfl


theorem node_derivative_zero (x : Fin 50 → F) (a : F)
    (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a) (s : N) (hs : pivotRow x s = 0) :
    nodeDerivative x s 0 = 0 ∧ nodeDerivative x 0 s = 0 := by
  have h : nodeDerivative x s 0 = 0 := by
    rw [node_derivative_first x a hM,node_lower_zero x s hs]
    funext i
    fin_cases i <;> simp [nodeEmbed]
  refine ⟨h,?_⟩
  rw [←h]
  funext i
  exact add_comm _ _

theorem node_omega_mixed (x : Fin 50 → F) (a : F)
    (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a)
    (h₃ : pivotRow x 3 = 0) (h₄ : pivotRow x 4 = 0) (s : N) (hs : pivotRow x s = 0)
    (i : Fin 10) :
    pfaffianOmegaOrderedCoefficient x i 0 s + pfaffianOmegaOrderedCoefficient x i s 0 =
      if i = 2 then a * (nodePair x 4 s + nodePair x s 4)
      else if i = 3 then -(a * (nodePair x 3 s + nodePair x s 3)) else 0 := by
  have h₀ : pivotRow x 0 = 0 := by
    rw [pivotRow,hM]
    funext j
    fin_cases j <;> rfl
  have hz : nodeDerivative x 0 0 = 0 := (node_derivative_zero x a hM 0 h₀).1
  have hs' := (node_derivative_zero x a hM s hs).2
  have h₃' := (node_derivative_zero x a hM 3 h₃).1
  have h₄' := (node_derivative_zero x a hM 4 h₄).1
  rw [node_omega_contraction,node_omega_contraction]
  fin_cases i <;> norm_num [pfaffianOmegaComplement,hz,hs',h₃',h₄',
    node_mixed_contraction x a hM 3 s h₃ hs,node_mixed_contraction x a hM 4 s h₄ hs]
  all_goals
    rw [node_derivative_first x a hM,node_derivative_polar x 4 s,
      node_lower_polar _ _ (node_lower_zero x s hs) (node_lower_zero x 4 h₄),smul_dotProduct,
      node_lower_contraction,node_lower_zero x 3 h₃,map_zero,dotProduct_zero,neg_zero,smul_zero]


theorem node_mixed_column (x : Fin 50 → F) (a : F)
    (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a)
    (h₃ : pivotRow x 3 = 0) (h₄ : pivotRow x 4 = 0)
    (s : N) (hs : s = 3 ∨ s = 4) (i : Fin 15) :
    pfaffianDiscriminantMatrix x i ⟨s.val,by omega⟩ =
      if i = 7 then a * (nodePair x 4 s + nodePair x s 4)
      else if i = 8 then -(a * (nodePair x 3 s + nodePair x s 3)) else 0 := by
  have hz : pivotRow x s = 0 := by rcases hs with rfl|rfl; exact h₃; exact h₄
  have hm : pfaffianQuadraticMonomial ⟨s.val,by omega⟩ = (0,s) := by
    rcases hs with rfl|rfl <;> rfl
  rw [pfaffianDiscriminantMatrix]
  split
  · rename_i hi
    have he : i ≠ 7 := by omega
    have hf : i ≠ 8 := by omega
    rw [ite_eq_right he,ite_eq_right hf,orderedQuadraticCoeff,hm,ite_eq_right (show 0 ≠ s by omega),
      add_comm,←pfaffianDerivativeCoefficient,pivot_derivative x a hM,hz]
    have h : ![0,0,a*(0:T → F) 2,-a*(0:T → F) 1,a*(0:T → F) 0] = (0:N → F) := by
      funext j
      fin_cases j <;> simp
    rw [h]
    rfl
  · rename_i hi
    let j : Fin 10 := ⟨i.val-5,by omega⟩
    rw [orderedQuadraticCoeff,hm,ite_eq_right (show 0 ≠ s by omega),
      node_omega_mixed x a hM h₃ h₄ s hz]
    have h₇ : j = 2 ↔ i = 7 := by rw [Fin.ext_iff,Fin.ext_iff]; change i.val - 5 = 2 ↔ i.val = 7; omega
    have h₈ : j = 3 ↔ i = 8 := by rw [Fin.ext_iff,Fin.ext_iff]; change i.val - 5 = 3 ↔ i.val = 8; omega
    change (if j = 2 then _ else if j = 3 then _ else _) = _
    simp only [h₇,h₈]

end SelmerRank.HigherRecord
