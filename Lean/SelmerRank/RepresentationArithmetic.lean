import SelmerRank.QuarticInvariants
import SelmerRank.ArchLatticeError
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical

namespace SelmerRank

inductive SelmerRepresentation
  | quartic | cubic | quadrics | alternating
  deriving DecidableEq

def SelmerRepresentation.dim : SelmerRepresentation → ℕ
  | .quartic => 5
  | .cubic => 10
  | .quadrics => 20
  | .alternating => 50

def SelmerRepresentation.discDegree : SelmerRepresentation → ℕ
  | .quartic => 6
  | .cubic => 12
  | .quadrics => 24
  | .alternating => 60

def SelmerRepresentation.invariantDegreeA : SelmerRepresentation → ℕ
  | .quartic => 2
  | .cubic => 4
  | .quadrics => 8
  | .alternating => 20

def SelmerRepresentation.invariantDegreeB : SelmerRepresentation → ℕ
  | .quartic => 3
  | .cubic => 6
  | .quadrics => 12
  | .alternating => 30

theorem representation_degrees (V : SelmerRepresentation) :
    6*V.dim=5*V.discDegree ∧ 3*V.invariantDegreeA=V.discDegree ∧
    2*V.invariantDegreeB=V.discDegree ∧ V.invariantDegreeA+V.invariantDegreeB=V.dim := by
  cases V <;> decide

variable {R : Type} [CommRing R]

/-- Binary quartic resolvent of the pair of quaternary quadratic forms. -/
def quadricResolvent (Q P : Matrix (Fin 4) (Fin 4) R) (x y : R) : R :=
  16*Matrix.det (x • Q+y • P)

theorem quadricResolvent_scale (Q P : Matrix (Fin 4) (Fin 4) R) (x y t : R) :
    quadricResolvent (t • Q) (t • P) x y = t^4*quadricResolvent Q P x y := by
  unfold quadricResolvent
  rw [show x • (t • Q)+y • (t • P) = t • (x • Q+y • P) by
    simp only [smul_smul,smul_add,mul_comm x t,mul_comm y t],
    Matrix.det_smul,Fintype.card_fin]
  ring

theorem quadricResolvent_congruence (Q P g : Matrix (Fin 4) (Fin 4) R) (x y : R) :
    quadricResolvent (g.transpose*Q*g) (g.transpose*P*g) x y =
      g.det^2*quadricResolvent Q P x y := by
  unfold quadricResolvent
  rw [show x • (g.transpose*Q*g)+y • (g.transpose*P*g)=g.transpose*(x • Q+y • P)*g by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul],
    Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  ring

/-- The three pivot Pfaffians generate the other two after inverting
the pivot. The cleared identities hold over every commutative ring. -/
theorem pfaffian_pivot_relations (a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 : R) :
    a12*(a13*a45-a14*a35+a15*a34) =
      a13*(a12*a45-a14*a25+a15*a24)-
      a14*(a12*a35-a13*a25+a15*a23)+
      a15*(a12*a34-a13*a24+a14*a23) ∧
    a12*(a23*a45-a24*a35+a25*a34) =
      a23*(a12*a45-a14*a25+a15*a24)-
      a24*(a12*a35-a13*a25+a15*a23)+
      a25*(a12*a34-a13*a24+a14*a23) := by
  constructor <;> ring

theorem pfaffian_pivot_suffices (a12 : Rˣ) (a13 a14 a15 a23 a24 a25 a34 a35 a45 : R)
    (h34 : (a12:R)*a34-a13*a24+a14*a23=0)
    (h35 : (a12:R)*a35-a13*a25+a15*a23=0)
    (h45 : (a12:R)*a45-a14*a25+a15*a24=0) :
    a13*a45-a14*a35+a15*a34=0 ∧ a23*a45-a24*a35+a25*a34=0 := by
  obtain ⟨h₁,h₂⟩ := pfaffian_pivot_relations (a12:R) a13 a14 a15 a23 a24 a25 a34 a35 a45
  rw [h34,h35,h45] at h₁ h₂
  simp only [mul_zero,sub_zero,add_zero] at h₁ h₂
  exact ⟨(a12.isUnit.mul_right_eq_zero.mp h₁),(a12.isUnit.mul_right_eq_zero.mp h₂)⟩

/-- Center scalars in the two higher-degree representations act trivially.
For level four the variable matrix scales by t and the equation basis
by t⁻²; for level five the congruence scales by t and the linear
combination by t⁻². -/
theorem representation_center_trivial {F : Type} [Field F] (t : Fˣ) (Q : Matrix (Fin 4) (Fin 4) F)
    (P : Matrix (Fin 5) (Fin 5) F) :
    ((t:F)⁻¹)^2 • ((t:F)^2 • Q) = Q ∧
      ((t:F)⁻¹)^2 • ((t:F)^2 • P) = P := by
  simp [smul_smul]

end SelmerRank
