import SelmerRank.PfaffianForbiddenData
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false
noncomputable section
open Matrix Module
open scoped Classical BigOperators

namespace SelmerRank
variable {F : Type} [Field F]

/-- The six coordinates of a four-by-four alternating submatrix. -/
def fourAlternatingEntryMap (A : AlternatingFive F) :
    PfaffianCoordinates F →ₗ[F] (Fin 6 → F) :=
  LinearMap.pi ![pfaffianEntryLinear A 0 1,pfaffianEntryLinear A 0 2,
    pfaffianEntryLinear A 0 3,pfaffianEntryLinear A 1 2,
    pfaffianEntryLinear A 1 3,pfaffianEntryLinear A 2 3]

def fourAlternatingQuadratic (F : Type) [Field F] : QuadraticForm F (Fin 6 → F) :=
  QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 5) -
    QuadraticMap.linMulLin (LinearMap.proj 1) (LinearMap.proj 4) +
    QuadraticMap.linMulLin (LinearMap.proj 2) (LinearMap.proj 3)

theorem fourAlternatingQuadratic_apply (x : Fin 6 → F) :
    fourAlternatingQuadratic F x=x 0*x 5-x 1*x 4+x 2*x 3 := by
  simp [fourAlternatingQuadratic,QuadraticMap.linMulLin_apply]

theorem fourAlternatingQuadratic_polar (x y : Fin 6 → F) :
    (fourAlternatingQuadratic F).polarBilin x y =
      x 0*y 5+y 0*x 5-x 1*y 4-y 1*x 4+x 2*y 3+y 2*x 3 := by
  rw [QuadraticMap.polarBilin_apply_apply]
  unfold QuadraticMap.polar
  simp only [fourAlternatingQuadratic_apply,Pi.add_apply]
  ring

theorem fourAlternatingQuadratic_nondegenerate :
    (fourAlternatingQuadratic F).polarBilin.Nondegenerate := by
  have hleft : ∀ x : Fin 6→F, (∀ y : Fin 6→F, (fourAlternatingQuadratic F).polarBilin x y=0) → x=0 := by
    intro x hx
    funext i
    have h0 := hx (Pi.single 0 1)
    have h1 := hx (Pi.single 1 1)
    have h2 := hx (Pi.single 2 1)
    have h3 := hx (Pi.single 3 1)
    have h4 := hx (Pi.single 4 1)
    have h5 := hx (Pi.single 5 1)
    rw [fourAlternatingQuadratic_polar] at h0 h1 h2 h3 h4 h5
    simp at h0 h1 h2 h3 h4 h5
    fin_cases i <;> assumption
  refine ⟨hleft,?_⟩
  intro y hy
  apply hleft y
  intro x
  rw [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar_comm,
    ← QuadraticMap.polarBilin_apply_apply]
  exact hy x

theorem fourAlternating_isotropic_finrank (U : Submodule F (Fin 6 → F))
    (hU : ∀ x∈U, fourAlternatingQuadratic F x=0) : finrank F U≤3 := by
  let B : LinearMap.BilinForm F (Fin 6→F) := (fourAlternatingQuadratic F).polarBilin
  have hle : U≤B.orthogonal U := by
    intro x hx y hy
    change (fourAlternatingQuadratic F).polarBilin y x=0
    rw [QuadraticMap.polarBilin_apply_apply]
    unfold QuadraticMap.polar
    rw [hU _ (U.add_mem hy hx),hU _ hy,hU _ hx,sub_zero,sub_zero]
  have h := Submodule.finrank_mono hle
  rw [LinearMap.BilinForm.finrank_orthogonal (fourAlternatingQuadratic_nondegenerate (F:=F))] at h
  have hd : finrank F (Fin 6→F)=6 := by simp
  rw [hd] at h
  omega

theorem fourAlternatingEntryMap_quadratic (A : AlternatingFive F) (t : PfaffianCoordinates F) :
    fourAlternatingQuadratic F (fourAlternatingEntryMap A t)=pfaffianQuadratic A 0 1 2 3 t := by
  rw [fourAlternatingQuadratic_apply,pfaffianQuadratic_apply,pfaffianFour]
  simp [fourAlternatingEntryMap,pfaffianEntryLinear_apply]

/-- A two-dimensional vector subspace contained in the Pfaffian cone
would give a projective line, contained in some hyperplane. -/
theorem pfaffian_no_line_unrestricted [Infinite F] (A : AlternatingFive F)
    (h : PfaffianFiniteHyperplaneIntersections A)
    (U : Submodule F (PfaffianCoordinates F)) (hU : 2≤finrank F U)
    (hcurve : ∀ t∈U, pfaffianCurvePoint A t) : False := by
  obtain ⟨e,he⟩ := exists_linearEmbedding_of_le_finrank 2 hU
  let f := U.subtype.comp e
  have hf : Function.Injective f := U.subtype_injective.comp he
  let W := LinearMap.range f
  have hw : finrank F W=2 := by rw [LinearMap.finrank_range_of_inj hf]; simp
  have hproper : W<⊤ := by
    apply lt_of_le_of_ne le_top
    intro he
    rw [he,finrank_top] at hw
    have hd : finrank F (PfaffianCoordinates F)=5 := by simp [PfaffianCoordinates]
    omega
  obtain ⟨l,hl,hwl⟩ := W.exists_le_ker_of_lt_top hproper
  exact pfaffian_no_line A h W hw.ge l hl
    (fun t ht=>LinearMap.mem_ker.mp (hwl ht))
    (fun t ht=>by obtain ⟨x,rfl⟩ := ht; exact hcurve _ (e x).property)

/-- An identically zero first Pfaffian forces a two-dimensional
kernel of the four-by-four restriction, giving a line in the curve. -/
theorem pfaffian_firstQuadratic_ne_zero [Infinite F] (A : AlternatingFive F)
    (h : PfaffianFiniteHyperplaneIntersections A) : pfaffianQuadratic A 0 1 2 3≠0 := by
  intro hz
  let E := fourAlternatingEntryMap A
  have hdim : finrank F (LinearMap.range E)≤3 := by
    apply fourAlternating_isotropic_finrank
    rintro x ⟨t,rfl⟩
    rw [fourAlternatingEntryMap_quadratic,hz]
    rfl
  have hk := E.finrank_range_add_finrank_ker
  have hV : finrank F (PfaffianCoordinates F)=5 := by simp [PfaffianCoordinates]
  rw [hV] at hk
  apply pfaffian_no_line_unrestricted A h (LinearMap.ker E) (by omega)
  intro t ht
  have he := LinearMap.mem_ker.mp ht
  have hh (i : Fin 6) := congrFun he i
  apply pfaffianCurvePoint_of_topFourZero A t
  · simpa [E,fourAlternatingEntryMap,pfaffianEntryLinear_apply] using hh 0
  · simpa [E,fourAlternatingEntryMap,pfaffianEntryLinear_apply] using hh 1
  · simpa [E,fourAlternatingEntryMap,pfaffianEntryLinear_apply] using hh 2
  · simpa [E,fourAlternatingEntryMap,pfaffianEntryLinear_apply] using hh 3
  · simpa [E,fourAlternatingEntryMap,pfaffianEntryLinear_apply] using hh 4
  · simpa [E,fourAlternatingEntryMap,pfaffianEntryLinear_apply] using hh 5

end SelmerRank
