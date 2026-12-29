import SelmerRank.QuadricForbiddenPatterns

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

def linearSquareQuadraticQuartic (a b c d e : R) : BinaryQuartic R :=
  ⟨a^2*c,a^2*d+2*a*b*c,a^2*e+2*a*b*d+b^2*c,2*a*b*e+b^2*d,b^2*e⟩

theorem linearSquareQuadraticQuartic_eval (a b c d e x y : R) :
    (linearSquareQuadraticQuartic a b c d e).eval x y =
      (a*x+b*y)^2*(c*x^2+d*x*y+e*y^2) := by
  unfold linearSquareQuadraticQuartic BinaryQuartic.eval
  ring

theorem linearSquareQuadraticQuartic_discriminant (a b c d e : R) :
    (linearSquareQuadraticQuartic a b c d e).discInvariant=0 := by
  unfold linearSquareQuadraticQuartic BinaryQuartic.discInvariant BinaryQuartic.I BinaryQuartic.J
  ring

variable {F : Type} [Field F] [CharZero F]

/-- The third quadric pattern is a repeated linear factor, even when
the linear factor vanishes identically. -/
theorem quadricForbidden_firstRowPair (Q P : Matrix (Fin 4) (Fin 4) F)
    (hQ : ∀ j : Fin 4, j.val<3 → Q 0 j=0) (hP : ∀ j : Fin 4, j.val<3 → P 0 j=0)
    (hQs : Q.transpose=Q) (hPs : P.transpose=P) :
    (quadricResolventQuartic Q P).discInvariant=0 := by
  let a := Q 0 3
  let b := P 0 3
  let c := -16*(Q 1 1*Q 2 2-Q 1 2*Q 2 1)
  let d := -16*(Q 1 1*P 2 2+P 1 1*Q 2 2-Q 1 2*P 2 1-P 1 2*Q 2 1)
  let e := -16*(P 1 1*P 2 2-P 1 2*P 2 1)
  have hQsym (i j : Fin 4) : Q j i = Q i j := congrFun (congrFun hQs i) j
  have hPsym (i j : Fin 4) : P j i = P i j := congrFun (congrFun hPs i) j
  have he : quadricResolventQuartic Q P = linearSquareQuadraticQuartic a b c d e := by
    apply BinaryQuartic.eq_of_eval_eq
    intro x y
    rw [quadricResolventQuartic_eval,quadricResolvent,linearSquareQuadraticQuartic_eval]
    rw [determinant_firstRow_pair (x • Q+y • P) (fun j hj => by simp [hQ j hj,hP j hj])
      (fun i hi => by simp [hQsym 0 i,hPsym 0 i,hQ i hi,hP i hi])]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,a,b,c,d,e,hQsym 0 3,hPsym 0 3]
    ring
  rw [he,linearSquareQuadraticQuartic_discriminant]

end SelmerRank
