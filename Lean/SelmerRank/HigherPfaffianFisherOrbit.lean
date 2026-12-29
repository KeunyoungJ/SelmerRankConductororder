import SelmerRank.HigherPfaffianTate
import SelmerRank.HigherPfaffianOrbit
import Mathlib.Algebra.MvPolynomial.Funext

/-! Compare an invariant discriminant on the nonsingular open locus with the
determinant of the signed Pfaffians and differential quadrics. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace SelmerRank.HigherSiegel
open WeilPairAction

variable {F : Type} [Field F]

def fisherFiveSection (A B : F) (u : Fin 5 → F) : Mat 5 F :=
  !![0,-A*u 1-B*u 0,u 4,u 3,u 2;
     A*u 1+B*u 0,0,u 3,u 2,u 1;
     -u 4,-u 3,0,-u 1,0;
     -u 3,-u 2,u 1,0,u 0;
     -u 2,-u 1,0,-u 0,0]

theorem fisher_five_section (A B : F) (u : Fin 5 → F) :
    pfaffianForm (SectionKernel.pfaffianSection A B) u = fisherFiveSection A B u := by
  rw [tate_section]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tateForm,fisherFiveSection] <;> ring

def FisherFiveOpenOrbit : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F],
    ∃ P : MvPolynomial (Fin 50) F, P ≠ 0 ∧
      ∀ x : Fin 50 → F, eval x P ≠ 0 →
        ∃ (A B : F) (g h : Mat 5 F), g.det*h.det^2 ≠ 0 ∧
          (g.det*h.det^2)^12 * eval x P = -16*(4*A^3 + 27*B^2) ∧
          ∀ u, h.transpose * pfaffianForm x (g *ᵥ u) * h = fisherFiveSection A B u

theorem fisher_five_transform [CharZero F] (x : Fin 50 → F) (A B : F) (g h : Mat 5 F)
    (he : ∀ u, h.transpose * pfaffianForm x (g *ᵥ u) * h = fisherFiveSection A B u) :
    pfaffianVectorTransform x g h = SectionKernel.pfaffianSection A B := by
  apply pfaffian_form_injective
  funext u
  rw [pfaffian_form_transform,he,fisher_five_section]


theorem fisher_five_discriminant [CharZero F] (hInv : FisherPfaffianRelativeInvariantInput)
    (P : MvPolynomial (Fin 50) F) (hP : P ≠ 0)
    (h : ∀ x : Fin 50 → F, eval x P ≠ 0 →
      ∃ (A B : F) (g h : Mat 5 F), g.det*h.det^2 ≠ 0 ∧
        (g.det*h.det^2)^12 * eval x P = -16*(4*A^3 + 27*B^2) ∧
        ∀ u, h.transpose * pfaffianForm x (g *ᵥ u) * h = fisherFiveSection A B u) :
    MvPolynomial.map (Int.castRingHom F) pfaffianDiscriminantPolynomial = C 32 * P := by
  apply mul_left_cancel₀ hP
  apply MvPolynomial.funext
  intro x
  rw [map_mul,map_mul,map_mul,eval_C,pfaffianDiscriminantPolynomial_eval]
  by_cases hx : eval x P = 0
  · rw [hx,zero_mul,zero_mul]
  obtain ⟨A,B,g,b,hχ,hd,he⟩ := h x hx
  have hg := left_ne_zero_of_mul hχ
  have hb : b.det ≠ 0 := fun e => hχ (by rw [e,zero_pow (by decide),mul_zero])
  have hf := hInv F x g b hg hb
  rw [fisher_five_transform x A B g b he,pfaffianSection_discriminant] at hf
  congr 1
  apply mul_left_cancel₀ (pow_ne_zero 12 hχ)
  rw [←hf,mul_left_comm,hd]
  ring

theorem fisher_five_orbit (hInv : FisherPfaffianRelativeInvariantInput)
    (hF : FisherFiveOpenOrbit) : BhargavaHoPfaffianOrbit := by
  intro F _ _ _ x hx
  obtain ⟨P,hP,h⟩ := hF F
  have he := congrArg (eval x) (fisher_five_discriminant hInv P hP h)
  rw [pfaffianDiscriminantPolynomial_eval,map_mul,eval_C] at he
  have hx' : eval x P ≠ 0 := fun hz => hx (by rw [he,hz,mul_zero])
  obtain ⟨A,B,g,b,hχ,_,hf⟩ := h x hx'
  exact ⟨A,B,g,b,hχ,fisher_five_transform x A B g b hf⟩

end SelmerRank.HigherSiegel
