import SelmerRank.HigherPfaffianMarked

/-! The two matrices for the marked quintic, with the Tate
parameters expressed in terms of the two nonvanishing denominators. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F]

def markedSpan (h L : F) : Matrix (Fin 5) (Fin 5) F :=
  let r := 1+h
  let l := h*L
  let j := 1-l
  let t := r*l
  let v := r*(L-1)
  let f := ![-r*t,r*j-t,r,r+j,1]
  !![f 0,f 1,f 2,f 3,f 4;
     -r*t^2,t*r*j,t*r,t,0;
     -t^3,t^2*(j+h),t^2,0,0;
     -r*t^3,t^2*r,t^2,0,0;
     v*f 0-r*h*t,v*f 1+r*h*j,v*f 2+r*h,v*f 3+r*h,v*f 4]

def markedCompanion (h L : F) : Matrix (Fin 5) (Fin 5) F :=
  let r := 1+h
  let l := h*L
  let t := r*l
  let v := r*(L-1)
  let g := L-h
  let k := 2*l+L-1
  let x := r*L-1
  !![t*l*g,t*L,0,l*g,-L;t*l,t,0,l,-1;t^2*L,t*k,-t,l*(L+1),-L;
     t^3,t^2*x,-t^2,t*l,-t*L;v*t^2*L,t*(k*x-t),-t*x,t*(L^2-1),-v*L]

theorem marked_companion_det (h L : F) :
    (markedSpan h L).det = (1+h)^7*h^10*L^6 ∧
    (markedCompanion h L).det = (1+h)^4*h^10*L^7 := by
  simp [markedSpan,markedCompanion,det_succ_row_zero,Fin.sum_univ_succ,Fin.succAbove]
  constructor <;> ring

theorem marked_companion_form (h L : F) (x : Fin 5 → F) :
    let r := 1+h
    let j := 1-h*L
    let t := r*(h*L)
    let v := r*(L-1)
    let z := v*L
    let w := t-(v+j)*z
    let H := markedCompanion h L
    H.transpose * (-markedTateForm j t z w (w+j*z-t) (markedSpan h L *ᵥ x)) * H =
      (r^3*h^6*L^4) • tateForm j t x := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [markedCompanion,markedSpan,markedTateForm,markedSkew,tateForm,Matrix.mul_apply,
      Matrix.mulVec,dotProduct,Fin.sum_univ_five] <;> ring

theorem marked_span_point (h L : F) :
    let t := (1+h)*(h*L)
    markedSpan h L *ᵥ ![1,0,t,0,0] = (-(t^3*h)) • ![0,0,0,1,0] := by
  funext i
  fin_cases i <;> simp [markedSpan,Matrix.mulVec,dotProduct,Fin.sum_univ_five] <;> ring

end SelmerRank.HigherSiegel
