import SelmerRank.HigherPfaffianTateTranslation
import SelmerRank.HigherPfaffianPoints

/-! Point addition in the Tate equation, including the
two finite points with zero first affine coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F]

theorem tate_affine_span (t X Y : F) (hX : X ≠ 0) (h : Y*(Y+(1-t)*X-t)=X^2*(X-t)) :
    let Z := Y+(1-t)*X-t
    let f := (1+X)*Z+X^2
    let x := t*Y/X^2
    let y := t^2*(X^2-Y)/X^3
    tateSpan t *ᵥ ![1,X,Y,X^2,X*Y] = f • ![1,x,y,x^2,x*y] := by
  dsimp only
  let Z := Y+(1-t)*X-t
  let f := (1+X)*Z+X^2
  let w := Z+X^2
  have hf : f*Y=X^2*w := by
    dsimp [f,w,Z]
    linear_combination (1+X)*h
  have hw : w*Y=X^2*(X-t+Y) := by
    dsimp [w,Z]
    linear_combination h
  have hz : f-w=X*Z := by dsimp [f,w]; ring
  have he : f*(t*Y/X^2)=t*w := by
    rw [←mul_div_assoc,mul_left_comm,hf]
    field_simp
  have hy : f*(t^2*(X^2-Y)/X^3)=t^2*Z := by
    rw [←mul_div_assoc,mul_left_comm,mul_sub,hf,show f*X^2-X^2*w=X^3*Z by linear_combination X^2*hz]
    field_simp
  have he₂ : f*(t*Y/X^2)^2=t^2*(X-t+Y) := by
    rw [sq,←mul_assoc,he,←mul_div_assoc,mul_left_comm,mul_assoc t w Y,hw]
    field_simp
  have hxy : f*(t*Y/X^2*(t^2*(X^2-Y)/X^3))=t^3*(X-t) := by
    rw [mul_comm (t*Y/X^2),←mul_assoc,hy,←mul_div_assoc,mul_left_comm,mul_assoc (t^2) Z Y,mul_comm Z Y,show Y*Z=X^2*(X-t) from h]
    field_simp
  have hm : f • ![1,t*Y/X^2,t^2*(X^2-Y)/X^3,(t*Y/X^2)^2,t*Y/X^2*(t^2*(X^2-Y)/X^3)] =
      ![f*1,f*(t*Y/X^2),f*(t^2*(X^2-Y)/X^3),f*(t*Y/X^2)^2,
        f*(t*Y/X^2*(t^2*(X^2-Y)/X^3))] := by
    funext i
    fin_cases i <;> rfl
  change _ = f • _
  rw [hm,he,hy,he₂,hxy]
  funext i
  fin_cases i <;> simp [tateSpan,Matrix.mulVec,dotProduct,Fin.sum_univ_five,f,w,Z] <;> ring

theorem tate_span_zero (t : F) :
    tateSpan t *ᵥ ![1,0,0,0,0] = -t • ![1,t,t^2,t^2,t^3] ∧
    tateSpan t *ᵥ ![1,0,t,0,0] = (-t^4) • ![0,0,0,0,1] ∧
    tateSpan t *ᵥ ![0,0,0,0,1] = ![1,0,0,0,0] := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    simp [tateSpan,Matrix.mulVec,dotProduct,Fin.sum_univ_five] <;> ring

theorem tate_shift_point (p q m u x y : F) :
    tateShift p q m u *ᵥ ![1,x,y,x^2,x*y] =
      ![1,p+u^2*x,q+m*u^2*x+u^3*y,(p+u^2*x)^2,(p+u^2*x)*(q+m*u^2*x+u^3*y)] := by
  funext i
  fin_cases i <;> simp [tateShift,Matrix.mulVec,dotProduct,Fin.sum_univ_five] <;> ring

theorem tate_shift_origin (p q m u : F) :
    tateShift p q m u *ᵥ ![0,0,0,0,1] = u^5 • ![0,0,0,0,1] := by
  funext i
  fin_cases i <;> simp [tateShift,Matrix.mulVec,dotProduct,Fin.sum_univ_five]


theorem tate_affine_add [CharZero F] (A B p q m u t X Y : F) (hu : u ≠ 0) (hX : X ≠ 0)
    (h : q^2=p^3+A*p+B) (hm : 2*m*q=3*p^2+A)
    (hk : m^2-3*p=t*u^2) (hj : 2*m=(1-t)*u) (hq : 2*q= -t*u^3)
    (he : (q+m*u^2*X+u^3*Y)^2=(p+u^2*X)^3+A*(p+u^2*X)+B) :
    let s := m+u*Y/X
    let x := t*Y/X^2
    let y := t^2*(X^2-Y)/X^3
    Y*(Y+(1-t)*X-t) = X^2*(X-t) ∧
    s^2-p-(p+u^2*X) = p+u^2*x ∧
    s*(p-(p+u^2*x))-q = q+m*u^2*x+u^3*y := by
  dsimp only
  have hy : Y*(Y+(1-t)*X-t)=X^2*(X-t) := by
    apply mul_left_cancel₀ (pow_ne_zero 6 hu)
    linear_combination he-h-u^2*X*hm-u^4*X^2*hk-u^5*X*Y*hj-u^3*Y*hq
  refine ⟨hy,?_,?_⟩
  · field_simp
    linear_combination u^2*hy+X^2*hk+u*X*Y*hj
  · field_simp
    linear_combination -t*u^3*hy-t*u^2*X*Y*hj-X^3*hq

end SelmerRank.HigherSiegel
