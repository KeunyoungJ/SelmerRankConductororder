import SelmerRank.QuarticChartJacobian
import SelmerRank.QuarticLocalPlaceWeight
import SelmerRank.QuarticHalfTransport

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F]

def quarticProjectiveChartMatrix (a b c : F) : Matrix (Fin 2) (Fin 2) F :=
  !![a,b;c,1]

def quarticProjectiveChartDirection (u : Fin 3→F) : Matrix (Fin 2) (Fin 2) F :=
  !![u 0,u 1;u 2,0]

def quarticLieCoordinates (X : Matrix (Fin 2) (Fin 2) F) : Fin 3→F :=
  ![X 0 0-X 1 1,X 0 1,X 1 0]

omit [CharZero F] in
theorem quarticProjectiveChartMatrix_inv (a b c : F) (h : a-b*c≠0) :
    (quarticProjectiveChartMatrix a b c)⁻¹=(a-b*c)⁻¹ • !![1,-b;-c,a] := by
  have he : quarticProjectiveChartMatrix a b c * !![1,-b;-c,a]=(a-b*c) • (1:Matrix (Fin 2) (Fin 2) F) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [quarticProjectiveChartMatrix,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul,he,smul_smul,inv_mul_cancel₀ h,one_smul]

omit [CharZero F] in
theorem quarticProjectiveChartDerivative_eq (a b c : F) (h : a-b*c≠0) (u : Fin 3→F) :
    quarticLieCoordinates ((quarticProjectiveChartMatrix a b c)⁻¹*quarticProjectiveChartDirection u)=
      quarticProjectiveChartDerivative a b c *ᵥ u := by
  rw [quarticProjectiveChartMatrix_inv a b c h]
  funext i
  fin_cases i <;>
    simp [quarticLieCoordinates,quarticProjectiveChartDirection,quarticProjectiveChartDerivative,
      Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Fin.sum_univ_three]
  all_goals ring

def quarticChartAugmentIndex : Fin 3⊕Fin 2 ≃ Fin 5 :=
  Equiv.ofBijective (Sum.elim ![0,1,2] ![3,4]) (by decide)

def quarticAugmentedChartDerivative (f : BinaryQuartic F) (a b c : F) (u v : Fin 5→F) :
    Matrix (Fin 3⊕Fin 2) (Fin 3⊕Fin 2) F :=
  (f.augmentedTangent u v).submatrix quarticChartAugmentIndex quarticChartAugmentIndex *
    fromBlocks (quarticProjectiveChartDerivative a b c) 0 0 1

theorem quarticAugmentedChartDerivative_det (f : BinaryQuartic F) (a b c : F) (h : a-b*c≠0)
    (u v : Fin 5→F) :
    (quarticAugmentedChartDerivative f a b c u v).det=
      3072*(a-b*c)⁻¹^2*(dotProduct f.gradientA u*dotProduct f.gradientB v-
        dotProduct f.gradientA v*dotProduct f.gradientB u) := by
  rw [quarticAugmentedChartDerivative,det_mul,det_submatrix_equiv_self,det_fromBlocks_zero₂₁,
    det_one,mul_one,quarticProjectiveChartDerivative_det a b c h,f.normalized_wedge_directions]
  ring

/-- Every soluble nonsingular quartic over an arbitrary characteristic
zero field can be placed in one of the two explicit model families. -/
theorem quarticLocalSoluble_normalForm (f : BinaryQuartic F) (hf : f.nonsingular) (hs : quarticLocalSoluble f) :
    ∃ g : Matrix (Fin 2) (Fin 2) F,g.det≠0 ∧
      (f.transform g=trivialQuartic f.normalizedA f.normalizedB ∨
        ∃ x y : F,y^2=x^3+f.normalizedA*x+f.normalizedB ∧ f.transform g=pointQuartic f.normalizedA x y) := by
  obtain ⟨x,y,w,hxy,hw⟩ := hs
  by_cases h : w=0
  · have hzero : f.eval x y=0 := by rw [←hw,h]; norm_num
    obtain ⟨g,hg,he⟩ := f.rational_root_trivial hf x y hxy hzero
    exact ⟨g,hg,Or.inl he⟩
  · obtain ⟨g,a,b,hg,hp,he⟩ := QuarticHalf.normalForm f x y w hxy h hw
    exact ⟨g,hg.trans_ne h,Or.inr ⟨a,b,hp,he⟩⟩

theorem quarticTrivialSection_invariantJacobian (A B : F) :
    let f := trivialQuartic A B
    let u : Fin 5→F := ![0,0,0,4,0]
    let v : Fin 5→F := ![0,0,0,0,4]
    dotProduct f.gradientA u*dotProduct f.gradientB v-
      dotProduct f.gradientA v*dotProduct f.gradientB u=1 := by
  simp [BinaryQuartic.gradientA,BinaryQuartic.gradientB,BinaryQuartic.gradientI,BinaryQuartic.gradientJ,
    trivialQuartic,dotProduct,Fin.sum_univ_succ]
  norm_num

theorem quarticPointYSection_invariantJacobian (A x y : F) :
    let f := pointQuartic A x y
    let u : Fin 5→F := ![0,0,0,0,-4]
    let v : Fin 5→F := ![0,0,0,8,0]
    dotProduct f.gradientA u*dotProduct f.gradientB v-
      dotProduct f.gradientA v*dotProduct f.gradientB u=2*y := by
  simp [BinaryQuartic.gradientA,BinaryQuartic.gradientB,BinaryQuartic.gradientI,BinaryQuartic.gradientJ,
    pointQuartic,dotProduct,Fin.sum_univ_succ]
  ring

theorem quarticPointXSection_invariantJacobian (A x : F) :
    let f := pointQuartic A x 0
    let u : Fin 5→F := ![0,0,0,0,-4]
    let v : Fin 5→F := ![0,0,-6,0,-6*x]
    dotProduct f.gradientA u*dotProduct f.gradientB v-
      dotProduct f.gradientA v*dotProduct f.gradientB u= -(3*x^2+A) := by
  simp [BinaryQuartic.gradientA,BinaryQuartic.gradientB,BinaryQuartic.gradientI,BinaryQuartic.gradientJ,
    pointQuartic,dotProduct,Fin.sum_univ_succ]
  ring

end SelmerRank
