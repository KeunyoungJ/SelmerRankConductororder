import SelmerRank.QuarticRationalOrbitCount
import SelmerRank.LocalInertia

set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open scoped Classical

namespace SelmerRank
variable {R k : Type} [CommRing R] [IsDomain R] [Field k]

def BinaryQuartic.affineDividedDifference (f : BinaryQuartic R) (x y : R) : R :=
  f.a₀*(x^3+x^2*y+x*y^2+y^3)+f.a₁*(x^2+x*y+y^2)+f.a₂*(x+y)+f.a₃

omit [IsDomain R] in
theorem BinaryQuartic.affineDividedDifference_mul (f : BinaryQuartic R) (x y : R) :
    (x-y)*f.affineDividedDifference x y=f.eval x 1-f.eval y 1 := by
  unfold BinaryQuartic.affineDividedDifference BinaryQuartic.eval
  ring

omit [IsDomain R] in
theorem BinaryQuartic.substitute_discInvariant (f : BinaryQuartic R) (a b c d : R) :
    (f.substitute a b c d).discInvariant=(a*d-b*c)^12*f.discInvariant := by
  rw [BinaryQuartic.discInvariant,BinaryQuartic.substitute_I,BinaryQuartic.substitute_J,
    BinaryQuartic.discInvariant]
  ring

omit [IsDomain R] in
theorem BinaryQuartic.translate_discInvariant (f : BinaryQuartic R) (x : R) :
    (f.translate x).discInvariant=f.discInvariant := by
  rw [BinaryQuartic.translate,BinaryQuartic.substitute_discInvariant]
  simp

/-- Two distinct integral affine roots cannot have the same reduction
when the reduced quartic discriminant is nonzero. -/
theorem BinaryQuartic.affine_root_reduction_injective (f : BinaryQuartic R)
    (φ : R→+*k) (hd : φ f.discInvariant≠0) (x y : R)
    (hx : f.eval x 1=0) (hy : f.eval y 1=0) (he : φ x=φ y) : x=y := by
  by_contra hne
  have hD : f.affineDividedDifference x y=0 := by
    have h := f.affineDividedDifference_mul x y
    rw [hx,hy,sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have h1 := congrArg φ hD
  have h2 := congrArg φ hx
  simp only [BinaryQuartic.affineDividedDifference,map_add,map_mul,map_pow,map_zero,← he] at h1
  simp only [BinaryQuartic.eval,map_add,map_mul,map_pow,map_one,map_zero] at h2
  let g := (f.map φ).translate (φ x)
  have h3 : g.a₃=0 := by
    simp [g,BinaryQuartic.map,BinaryQuartic.translate,BinaryQuartic.substitute]
    linear_combination h1
  have h4 : g.a₄=0 := by
    simp [g,BinaryQuartic.map,BinaryQuartic.translate,BinaryQuartic.substitute] at ⊢
    simpa using h2
  apply hd
  rw [← BinaryQuartic.map_discInvariant,← (f.map φ).translate_discInvariant (φ x)]
  exact g.discInvariant_zero_of_double_root h3 h4

omit [IsDomain R] in
def BinaryQuartic.reverse (f : BinaryQuartic R) : BinaryQuartic R :=
  ⟨f.a₄,f.a₃,f.a₂,f.a₁,f.a₀⟩

omit [IsDomain R] in
theorem BinaryQuartic.reverse_eval (f : BinaryQuartic R) (x y : R) :
    f.reverse.eval x y=f.eval y x := by
  unfold BinaryQuartic.reverse BinaryQuartic.eval
  ring

omit [IsDomain R] in
theorem BinaryQuartic.reverse_discInvariant (f : BinaryQuartic R) :
    f.reverse.discInvariant=f.discInvariant := by
  unfold BinaryQuartic.reverse BinaryQuartic.discInvariant BinaryQuartic.I BinaryQuartic.J
  ring

end SelmerRank
