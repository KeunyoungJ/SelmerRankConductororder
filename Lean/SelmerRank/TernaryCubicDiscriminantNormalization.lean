import SelmerRank.TernaryCubicLocalSeries
import SelmerRank.HomogeneousDiscriminantScale

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix
open scoped Classical BigOperators NumberField

namespace SelmerRank
variable {R : Type} [CommRing R]

def ternaryCubicWeierstrass (A B : R) : Fin 10→R :=
  ![-1,0,0,0,0,-A,0,1,0,-B]

theorem ternaryCubicWeierstrass_discriminant (A B : R) :
    ternaryCubicDiscriminant (ternaryCubicWeierstrass A B)=
      (-13824)*(-16*(4*A^3+27*B^2)) := by
  have hm : ternaryCubicDiscriminantMatrix (ternaryCubicWeierstrass A B)=
      !![-3,0,0,0,0,-A;
         0,0,0,0,2,0;
         0,0,-2*A,1,0,-3*B;
         0,0,48*A,24,0,72*B;
         0,48,0,0,0,0;
         24*A,0,144*B,0,0,-24*A^2] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ternaryCubicDiscriminantMatrix,ternaryCubicDerivatives,
      ternaryCubicHessianCoeffs,ternaryCubicWeierstrass] <;> ring
  rw [ternaryCubicDiscriminant,hm]
  simp [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.submatrix_apply,Fin.succAbove]
  ring

/-- The integral scaled discriminant Δ_* for c=6 in the manuscript,
with the constant implied by the Hessian determinant normalization. -/
def ternaryCubicDeltaStarData : HomogeneousDiscriminant 9 12 :=
  ternaryCubicDiscriminantData.scale (-157464) (by decide)

theorem ternaryCubicDeltaStar_eval (a : Fin 10→R) :
    ternaryCubicDeltaStarData.eval a=(-157464)*ternaryCubicDiscriminant a := by
  rw [ternaryCubicDeltaStarData,HomogeneousDiscriminant.scale_eval,ternaryCubicDiscriminantData_eval]
  norm_num

theorem ternaryCubicDeltaStar_Weierstrass (A B : R) :
    ternaryCubicDeltaStarData.eval (ternaryCubicWeierstrass A B)=6^12*(-16*(4*A^3+27*B^2)) := by
  rw [ternaryCubicDeltaStar_eval,ternaryCubicWeierstrass_discriminant]
  ring

variable {K : Type} [Field K] [NumberField K]

theorem ternaryCubicDeltaStar_badIdealSeries_summable :
    Summable (fun I : NonzeroIntegralIdeal K=>(I.val.absNorm:ℝ)^(1/48:ℝ)*
      representationIdealMass ternaryCubicDeltaStarData.badMass I) := by
  exact_mod_cast ternaryCubicDeltaStarData.badIdealSeries_summable (K:=K) (by decide) (by decide)

end SelmerRank
