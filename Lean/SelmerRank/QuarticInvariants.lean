import SelmerRank.CurveClasses
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank

variable {R : Type} [CommRing R]

structure BinaryQuartic (R : Type) where
  a₀ : R
  a₁ : R
  a₂ : R
  a₃ : R
  a₄ : R

def BinaryQuartic.I (f : BinaryQuartic R) : R :=
  12*f.a₀*f.a₄-3*f.a₁*f.a₃+f.a₂^2

def BinaryQuartic.J (f : BinaryQuartic R) : R :=
  72*f.a₀*f.a₂*f.a₄+9*f.a₁*f.a₂*f.a₃-27*f.a₀*f.a₃^2-27*f.a₁^2*f.a₄-2*f.a₂^3

def BinaryQuartic.eval (f : BinaryQuartic R) (x y : R) : R :=
  f.a₀*x^4+f.a₁*x^3*y+f.a₂*x^2*y^2+f.a₃*x*y^3+f.a₄*y^4

def trivialQuartic (A B : R) : BinaryQuartic R := ⟨0,4,0,4*A,4*B⟩

def pointQuartic (A x y : R) : BinaryQuartic R :=
  ⟨1,0,-6*x,8*y,-3*x^2-4*A⟩

theorem trivialQuartic_invariants (A B : R) :
    (trivialQuartic A B).I = -48*A ∧ (trivialQuartic A B).J = -1728*B := by
  constructor <;> simp [trivialQuartic,BinaryQuartic.I,BinaryQuartic.J] <;> ring

theorem pointQuartic_invariants (A B x y : R) (h : y^2=x^3+A*x+B) :
    (pointQuartic A x y).I = -48*A ∧ (pointQuartic A x y).J = -1728*B := by
  constructor
  · simp [pointQuartic,BinaryQuartic.I]; ring
  · simp [pointQuartic,BinaryQuartic.J]
    ring_nf
    linear_combination -1728*h

theorem quartic_discriminant (I J A B : R) (hI : I = -48*A) (hJ : J = -1728*B) :
    4*I^3-J^2 = 27*256*(-16*(4*A^3+27*B^2)) := by rw [hI,hJ]; ring

def BinaryQuartic.scaleCoeffs (t : R) (f : BinaryQuartic R) : BinaryQuartic R :=
  ⟨t*f.a₀,t*f.a₁,t*f.a₂,t*f.a₃,t*f.a₄⟩

theorem quartic_I_scale (t : R) (f : BinaryQuartic R) :
    (f.scaleCoeffs t).I = t^2*f.I := by unfold BinaryQuartic.scaleCoeffs BinaryQuartic.I; ring

theorem quartic_J_scale (t : R) (f : BinaryQuartic R) :
    (f.scaleCoeffs t).J = t^3*f.J := by unfold BinaryQuartic.scaleCoeffs BinaryQuartic.J; ring

/-- Cleared-denominator form of the shift in H eq:shift. -/
theorem pointQuartic_shift (A B ξ η u e t x y : R)
    (hu : u*ξ=η) (he : e=u^2-ξ) (hη : η^2=ξ^3+A*ξ+B) :
    ξ * (pointQuartic A ξ η).eval (t*x+u*y) y =
      ξ*t^4*x^4+4*ξ*t^3*u*x^3*y+6*ξ*t^2*e*x^2*y^2+
      4*ξ*t*u*e*x*y^3+(ξ*e^2+4*B)*y^4 := by
  unfold pointQuartic BinaryQuartic.eval
  rw [he,← hu]
  rw [← hu] at hη
  -- The point equation gives the only remaining constant coefficient relation.
  linear_combination (4*y^4)*hη

end SelmerRank
