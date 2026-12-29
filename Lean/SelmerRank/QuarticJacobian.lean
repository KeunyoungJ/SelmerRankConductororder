import SelmerRank.QuadricRepeatedFactor

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

def BinaryQuartic.gradientI (f : BinaryQuartic R) : Fin 5 → R :=
  ![12*f.a₄,-3*f.a₃,2*f.a₂,-3*f.a₁,12*f.a₀]

def BinaryQuartic.gradientJ (f : BinaryQuartic R) : Fin 5 → R :=
  ![72*f.a₂*f.a₄-27*f.a₃^2,9*f.a₂*f.a₃-54*f.a₁*f.a₄,
    72*f.a₀*f.a₄+9*f.a₁*f.a₃-6*f.a₂^2,9*f.a₁*f.a₂-54*f.a₀*f.a₃,
    72*f.a₀*f.a₂-27*f.a₁^2]

def BinaryQuartic.tangentDiagonal (f : BinaryQuartic R) : Fin 5 → R :=
  ![2*f.a₀,f.a₁,0,-f.a₃,-2*f.a₄]

def BinaryQuartic.tangentUpper (f : BinaryQuartic R) : Fin 5 → R :=
  ![0,4*f.a₀,3*f.a₁,2*f.a₂,f.a₃]

def BinaryQuartic.tangentLower (f : BinaryQuartic R) : Fin 5 → R :=
  ![f.a₁,2*f.a₂,3*f.a₃,4*f.a₄,0]

def BinaryQuartic.wedgeMatrix (f : BinaryQuartic R) (i j : Fin 5) : Matrix (Fin 5) (Fin 5) R :=
  fun k l => ![f.tangentDiagonal k,f.tangentUpper k,f.tangentLower k,
    if k=i then 1 else 0,if k=j then 1 else 0] l

set_option maxHeartbeats 6000000 in
/-- The invariant differential form for binary quartics, with the fixed
diagonal, upper, lower tangent basis of PGL₂. -/
theorem BinaryQuartic.wedge_identity (f : BinaryQuartic R) (i j : Fin 5) :
    27*(f.wedgeMatrix i j).det =
      f.gradientI i*f.gradientJ j-f.gradientI j*f.gradientJ i := by
  rw [Matrix.det_succ_column _ (4:Fin 5)]
  simp only [Fin.sum_univ_succ,wedgeMatrix]
  -- Expand the remaining four by four determinants along their last column.
  simp only [Matrix.det_succ_column _ (3:Fin 4),Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [wedgeMatrix,gradientI,gradientJ,tangentDiagonal,tangentUpper,tangentLower,Fin.succAbove] <;> ring

end SelmerRank
