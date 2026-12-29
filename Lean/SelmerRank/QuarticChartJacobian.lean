import SelmerRank.QuarticFirstOrder
import SelmerRank.QuarticProjectiveInvolution

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def BinaryQuartic.augmentedTangent (f : BinaryQuartic R) (u v : Fin 5→R) : Matrix (Fin 5) (Fin 5) R :=
  fun i j=>![f.tangentDiagonal i,f.tangentUpper i,f.tangentLower i,u i,v i] j

/-- The invariant wedge identity for arbitrary two transverse
directions, in the fixed diagonal/upper/lower order. -/
theorem BinaryQuartic.wedge_directions (f : BinaryQuartic R) (u v : Fin 5→R) :
    27*(f.augmentedTangent u v).det =
      dotProduct f.gradientI u*dotProduct f.gradientJ v-
        dotProduct f.gradientI v*dotProduct f.gradientJ u := by
  rw [Matrix.det_succ_column _ (4:Fin 5)]
  simp only [Fin.sum_univ_succ,BinaryQuartic.augmentedTangent]
  simp only [Matrix.det_succ_column _ (3:Fin 4),Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply]
  norm_num [BinaryQuartic.augmentedTangent,BinaryQuartic.gradientI,BinaryQuartic.gradientJ,BinaryQuartic.tangentDiagonal,
    BinaryQuartic.tangentUpper,BinaryQuartic.tangentLower,dotProduct,Fin.sum_univ_succ,Fin.succAbove]
  ring

variable {F : Type} [Field F] [CharZero F]

def BinaryQuartic.gradientA (f : BinaryQuartic F) : Fin 5→F :=
  fun i=> -f.gradientI i/48

def BinaryQuartic.gradientB (f : BinaryQuartic F) : Fin 5→F :=
  fun i=> -f.gradientJ i/1728

theorem BinaryQuartic.normalized_wedge_directions (f : BinaryQuartic F) (u v : Fin 5→F) :
    (f.augmentedTangent u v).det =
      3072*(dotProduct f.gradientA u*dotProduct f.gradientB v-
        dotProduct f.gradientA v*dotProduct f.gradientB u) := by
  have h := f.wedge_directions u v
  have ha (x : Fin 5→F) : dotProduct f.gradientA x= -dotProduct f.gradientI x/48 := by
    simp [BinaryQuartic.gradientA,dotProduct,Fin.sum_univ_succ]
    ring
  have hb (x : Fin 5→F) : dotProduct f.gradientB x= -dotProduct f.gradientJ x/1728 := by
    simp [BinaryQuartic.gradientB,dotProduct,Fin.sum_univ_succ]
    ring
  rw [ha,ha,hb,hb]
  linear_combination h/27

/-- The normalized right logarithmic differential of the chart
[[a,b],[c,1]], in the fixed diagonal/upper/lower basis. -/
def quarticProjectiveChartDerivative (a b c : F) : Matrix (Fin 3) (Fin 3) F :=
  (a-b*c)⁻¹ • !![1,c,-b;0,1,0;-c,0,a]

omit [CharZero F] in
theorem quarticProjectiveChartDerivative_det (a b c : F) (h : a-b*c≠0) :
    (quarticProjectiveChartDerivative a b c).det=(a-b*c)⁻¹^2 := by
  rw [quarticProjectiveChartDerivative,Matrix.det_smul,Fintype.card_fin,Matrix.det_fin_three]
  norm_num
  field_simp

end SelmerRank
