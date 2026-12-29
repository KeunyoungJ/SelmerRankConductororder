import SelmerRank.QuarticSingularMass

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank

variable {R : Type} [CommRing R]

/-- At an infinity double root only the leading coefficient derivative
can be nonzero. Its value detects both triple roots and a second double
root. -/
theorem BinaryQuartic.gradientDisc_infinity_double (f : BinaryQuartic R)
    (h₀ : f.a₀=0) (h₁ : f.a₁=0) (i : Fin 5) :
    f.gradientDisc i = if i=0 then 108*f.a₂^3*(4*f.a₂*f.a₄-f.a₃^2) else 0 := by
  fin_cases i <;> simp [BinaryQuartic.gradientDisc,BinaryQuartic.gradientI,BinaryQuartic.gradientJ,
    BinaryQuartic.I,BinaryQuartic.J,h₀,h₁] <;> ring

variable {F : Type} [Field F]

theorem BinaryQuartic.infinity_double_smooth_iff (f : BinaryQuartic F)
    (h₀ : f.a₀=0) (h₁ : f.a₁=0) (h₂ : (2:F)≠0) (h₃ : (3:F)≠0) :
    (∃ i, f.gradientDisc i≠0) ↔ f.a₂≠0 ∧ 4*f.a₂*f.a₄-f.a₃^2≠0 := by
  have h108 : (108:F)≠0 := by rw [show (108:F)=2^2*3^3 by ring]; exact mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)
  constructor
  · rintro ⟨i,hi⟩
    rw [f.gradientDisc_infinity_double h₀ h₁] at hi
    split at hi
    · exact ⟨pow_ne_zero_iff (by decide) |>.mp ((mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hi).1).2),
        (mul_ne_zero_iff.mp hi).2⟩
    · exact (hi rfl).elim
  · rintro ⟨ha,hb⟩
    refine ⟨0,?_⟩
    rw [f.gradientDisc_infinity_double h₀ h₁,ite_eq_left rfl]
    exact mul_ne_zero (mul_ne_zero h108 (pow_ne_zero _ ha)) hb

end SelmerRank
