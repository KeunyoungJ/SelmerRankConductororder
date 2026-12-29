import SelmerRank.CubicInvariantTransform

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]

def TernaryCubic.HasPoint (f : TernaryCubic F) : Prop :=
  ∃ x : Fin 3 → F, x ≠ 0 ∧ MvPolynomial.eval x f.val = 0

def TernaryCubic.evalAt (f : TernaryCubic F) (x y z : F) : F :=
  MvPolynomial.eval ![x,y,z] f.val

theorem TernaryCubic.evalAt_eq (f : TernaryCubic F) (x y z : F) :
    let a := f.coordinates
    f.evalAt x y z =
      a 0*x^3+a 1*x^2*y+a 2*x^2*z+a 3*x*y^2+a 4*x*y*z+a 5*x*z^2+
        a 6*y^3+a 7*y^2*z+a 8*y*z^2+a 9*z^3 := by
  exact (congrArg (fun h : TernaryCubic F => h.evalAt x y z)
    f.ofCoordinates_coordinates.symm).trans (ternaryCubic_eval f.coordinates x y z)

theorem TernaryCubic.evalAt_transform (f : TernaryCubic F) (g : Matrix (Fin 3) (Fin 3) F)
    (x y z : F) :
    (f.transform g).evalAt x y z = g.det⁻¹ *
      f.evalAt (g 0 0*x+g 0 1*y+g 0 2*z) (g 1 0*x+g 1 1*y+g 1 2*z) (g 2 0*x+g 2 1*y+g 2 2*z) := by
  let w := ![x,y,z]
  have hs (a : Fin 10 → F) :
      MvPolynomial.eval w (matrixSubstitution g (ternaryCubicOfCoeffs a)) =
        MvPolynomial.eval ![g 0 0*x+g 0 1*y+g 0 2*z,g 1 0*x+g 1 1*y+g 1 2*z,
          g 2 0*x+g 2 1*y+g 2 2*z] (ternaryCubicOfCoeffs a) := by
    simp [matrixSubstitution,ternaryCubicOfCoeffs,matrixLinearForms,Fin.sum_univ_three,w]
  rw [evalAt,transform,evalAt]
  simp only [map_mul,eval_C]
  have hh := hs f.coordinates
  rw [show ternaryCubicOfCoeffs f.coordinates=f.val from
    congrArg Subtype.val f.ofCoordinates_coordinates] at hh
  exact congrArg (g.det⁻¹ * ·) hh

theorem TernaryCubic.eq_of_evalAt [Infinite F] {f h : TernaryCubic F}
    (he : ∀ x y z, f.evalAt x y z = h.evalAt x y z) : f = h := by
  apply Subtype.ext
  apply MvPolynomial.funext
  intro v
  rw [show v = ![v 0, v 1, v 2] by funext i; fin_cases i <;> rfl]
  exact he _ _ _

theorem TernaryCubic.evalAt_ofCoordinates (a : Fin 10 → F) (x y z : F) :
    (ofCoordinates a).evalAt x y z =
      a 0*x^3+a 1*x^2*y+a 2*x^2*z+a 3*x*y^2+a 4*x*y*z+a 5*x*z^2+
        a 6*y^3+a 7*y^2*z+a 8*y*z^2+a 9*z^3 := ternaryCubic_eval a x y z

theorem TernaryCubic.first_point {f : TernaryCubic F} (hp : f.HasPoint) :
    ∃ g : Matrix (Fin 3) (Fin 3) F, g.det ≠ 0 ∧ (f.transform g).coordinates 0 = 0 := by
  obtain ⟨p,hp,hz⟩ := hp
  have h : ∃ g : Matrix (Fin 3) (Fin 3) F, g.det ≠ 0 ∧ ∀ i, g i 0 = p i := by
    by_cases h₀ : p 0 = 0
    · by_cases h₁ : p 1 = 0
      · have h₂ : p 2 ≠ 0 := by
          intro h
          exact hp (by funext i; fin_cases i <;> assumption)
        exact ⟨!![p 0,1,0;p 1,0,1;p 2,0,0],by simp [Matrix.det_fin_three,h₂],
          fun i => by fin_cases i <;> rfl⟩
      · exact ⟨!![p 0,1,0;p 1,0,0;p 2,0,1],by simp [Matrix.det_fin_three,h₁],
          fun i => by fin_cases i <;> rfl⟩
    · exact ⟨!![p 0,0,0;p 1,1,0;p 2,0,1],by simp [Matrix.det_fin_three,h₀],
        fun i => by fin_cases i <;> rfl⟩
  obtain ⟨g,hg,he⟩ := h
  refine ⟨g,hg,?_⟩
  have hh : (f.transform g).evalAt 1 0 0 = 0 := by
    rw [evalAt_transform,evalAt]
    simp only [he,mul_one,mul_zero,add_zero]
    rw [show ![p 0,p 1,p 2] = p by funext i; fin_cases i <;> rfl,hz,mul_zero]
  simpa only [evalAt_eq,one_pow,mul_one,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_pow (by decide : (3:ℕ) ≠ 0),add_zero] using hh

end SelmerRank
