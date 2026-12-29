import SelmerRank.PfaffianNonzeroQuadratic

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F]

def PfaffianInfiniteCurve (A : AlternatingFive F) : Prop :=
  (projectiveImage (F:=F) {t | pfaffianCurvePoint A t}).Infinite

/-- A nonzero Pfaffian quadratic cannot be a product of two linear
forms on a curve with infinite points and finite hyperplane sections. -/
theorem pfaffian_firstQuadratic_not_factor [Infinite F] (A : AlternatingFive F)
    (h : PfaffianFiniteHyperplaneIntersections A) (hi : PfaffianInfiniteCurve A)
    (l m : PfaffianCoordinates F →ₗ[F] F) (hl : l≠0)
    (he : ∀ t, pfaffianQuadratic A 0 1 2 3 t=l t*m t) : False := by
  have hm : m≠0 := by
    intro hm
    apply pfaffian_firstQuadratic_ne_zero A h
    ext t
    rw [he,hm,LinearMap.zero_apply,mul_zero]
    rfl
  apply hi
  apply ((h l hl).union (h m hm)).subset
  rintro p ⟨t,ht,hcurve,rfl⟩
  have hh := hcurve.1
  rw [← pfaffianQuadratic_apply,he] at hh
  rcases mul_eq_zero.mp hh with hzero|hzero
  · exact Or.inl ⟨t,ht,⟨hcurve,hzero⟩,rfl⟩
  · exact Or.inr ⟨t,ht,⟨hcurve,hzero⟩,rfl⟩

end SelmerRank
