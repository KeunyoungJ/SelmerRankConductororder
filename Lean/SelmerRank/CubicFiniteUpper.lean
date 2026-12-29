import SelmerRank.CubicLocalProjective
import SelmerRank.QuarticAdelicUpper

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {F : Type} [Field F]

def cubicUpperGL (s t : Fˣ) (b c d : F) : GL (Fin 3) F :=
  GeneralLinearGroup.mkOfDetNeZero !![(s:F),b,c;0,(t:F),d;0,0,1] (by
    rw [Matrix.det_fin_three]
    simp)

def cubicUpperPGL (s t : Fˣ) (b c d : F) : (PGL(Fin 3,F))ᵐᵒᵖ :=
  op (ProjGenLinGroup.mk (cubicUpperGL s t b c d))

theorem cubicUpperGL_one : cubicUpperGL (1:Fˣ) 1 0 0 0 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem cubicUpperPGL_one : cubicUpperPGL (1:Fˣ) 1 0 0 0 = 1 := by
  rw [cubicUpperPGL,cubicUpperGL_one,map_one,op_one]

theorem cubicUpperGL_mul (s t u v : Fˣ) (b c d e f g : F) :
    cubicUpperGL s t b c d * cubicUpperGL u v e f g =
      cubicUpperGL (s*u) (t*v) ((s:F)*e+b*v) ((s:F)*f+b*g+c) ((t:F)*g+d) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cubicUpperGL,Matrix.mul_apply,Fin.sum_univ_three]

theorem cubicUpperPGL_mul (s t u v : Fˣ) (b c d e f g : F) :
    cubicUpperPGL s t b c d * cubicUpperPGL u v e f g =
      cubicUpperPGL (u*s) (v*t) ((u:F)*b+e*t) ((u:F)*c+e*d+f) ((v:F)*d+g) := by
  simp only [cubicUpperPGL,← op_mul,← map_mul,cubicUpperGL_mul]

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localCubicUpper_mem (s t : (LocalField v)ˣ) (b c d : LocalField v)
    (hs : localValuation v (s:LocalField v) = 1) (ht : localValuation v (t:LocalField v) = 1)
    (hb : localValuation v b ≤ 1) (hc : localValuation v c ≤ 1) (hd : localValuation v d ≤ 1) :
    cubicUpperPGL s t b c d ∈ localCubicU v := by
  apply localCubicU_mem_gl
  refine ⟨?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [cubicUpperGL,hs,ht,hb,hc,hd]
  · change localValuation v (!![(s:LocalField v),b,c;0,(t:LocalField v),d;0,0,1] :
      Matrix (Fin 3) (Fin 3) (LocalField v)).det = 1
    rw [Matrix.det_fin_three]
    simp [map_mul,hs,ht]

end SelmerRank
