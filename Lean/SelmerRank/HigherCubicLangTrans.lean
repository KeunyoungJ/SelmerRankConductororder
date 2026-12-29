import SelmerRank.HigherCubicLangChord

/-! Translation of the common-root construction into the actual
projective matrix of the finite flex. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix SelmerRank.CubicFlex
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F]

theorem lang_flex_sign (A B u x y z k : F)
    (hx : y^2 = rhs A B x) (h₁ : k^2 = x+z+u)
    (h₂ : 2*k*y-(3*x^2+A)+(x-z)*(x-u) = 0) :
    (y-k*(x-u))^2 = rhs A B u := by
  unfold rhs at *
  linear_combination hx - (x-u)*h₂ + (x-u)^2*h₁

theorem lang_flex_translation (A u v m x y z w k : F)
    (h₁ : k^2 = x+z+u) (h₂ : w = k*(x-z)-y)
    (h₃ : 2*k*y-(3*x^2+A)+(x-z)*(x-u) = 0)
    (h₄ : v = y-k*(x-u)) (h₅ : 2*v*m = 3*u^2+A) (h₆ : m^2 = 3*u) :
    ∃ c : F, trans u v m *ᵥ ![z,w,1] = c • ![x,y,1] := by
  let e := x-u
  let d := z-u
  have ha : d+e = (k-m)*(k+m) := by
    unfold d e
    linear_combination -h₁+h₆
  have hb : d*e = 2*v*(m-k) := by
    unfold d e
    linear_combination h₃ - 2*(x-u)*h₁ + 2*k*h₄ - h₅
  have hc : 2*v*(d+e)+(k+m)*d*e = 0 := by
    rw [ha,show (k+m)*d*e=(k+m)*(d*e) by ring,hb]
    ring
  refine ⟨-(k+m)*d-2*v,?_⟩
  rw [h₂,show y = v+k*e from by unfold e; linear_combination -h₄]
  funext i
  unfold d e at *
  fin_cases i <;> simp [CubicFlex.trans,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  · linear_combination hc
  · linear_combination k*hc
  · ring

variable {k : Type} [Field k] [Fintype k]
local notation "L" => AlgebraicClosure k
local notation "φ" => algebraMap k L
local notation "σ" => FiniteField.frobeniusAlgHom k L

theorem lang_fixed_point (A B : k) (u v m : L) (h₂ : (2:L) ≠ 0)
    (h : Fintype.card k % 2 = 1)
    (hs : ∀ z : L, rhs (φ A) (φ B) z = 0 → 3*z^2+φ A ≠ 0)
    (hv : v^2 = rhs (φ A) (φ B) u) (hm : 2*v*m = 3*u^2+φ A) (hm' : m^2 = 3*u) :
    ∃ x y c : L, y^2 = rhs (φ A) (φ B) x ∧
      CubicFlex.trans u v m *ᵥ ![σ x,σ y,1] = c • ![x,y,1] := by
  obtain ⟨x,y,b,hy,hb,he,hf⟩ := lang_chord_exists A B u h₂ h hs
  have hg := (sq_eq_sq_iff_eq_or_eq_neg).mp ((lang_flex_sign _ _ _ _ _ _ _ hy hb hf).trans hv.symm)
  rcases hg with g|g
  · obtain ⟨c,hc⟩ := lang_flex_translation (φ A) u v m x y (σ x) (σ y) b hb he hf g.symm hm hm'
    exact ⟨x,y,c,hy,hc⟩
  · have h₁ : (-b)^2 = x+σ x+u := by rw [neg_sq,hb]
    have h₂' : σ (-y) = (-b)*(x-σ x)-(-y) := by rw [map_neg,he]; ring
    have h₃ : 2*(-b)*(-y)-(3*x^2+φ A)+(x-σ x)*(x-u) = 0 := by linear_combination hf
    have h₄ : v = -y-(-b)*(x-u) := by linear_combination g
    obtain ⟨c,hc⟩ := lang_flex_translation (φ A) u v m x (-y) (σ x) (σ (-y)) (-b) h₁ h₂' h₃ h₄ hm hm'
    exact ⟨x,-y,c,by rw [neg_sq,hy],hc⟩


end SelmerRank.HigherRecord
