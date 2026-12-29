import SelmerRank.HigherPfaffianTraceValue
import SelmerRank.HigherPfaffianTracePolynomial
import SelmerRank.PfaffianPairNormalization

/-! Determine the normalization of the integral trace polynomials from the weighted torus and a single short section. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

open MvPolynomial

theorem trace_section_weight (d : ℕ) (hd : 0 < d) :
    (pfaffianSectionInvariantPolynomial (tracePolynomial d)).IsWeightedHomogeneous ![4,6] d := by
  apply weightedHomogeneous_of_rational_scale _ ![4,6] d
  intro a
  rw [pfaffianSectionInvariantPolynomial_eval,pfaffianSectionInvariantPolynomial_eval]
  have h := trace_action_domain (SectionKernel.pfaffianSection (a 0) (a 1))
    pfaffianSectionTorusG pfaffianSectionTorusH
    (by norm_num [pfaffianSectionTorusG,det_diagonal,Fin.prod_univ_succ])
    (by norm_num [pfaffianSectionTorusH,det_diagonal,Fin.prod_univ_succ]) d hd
  rw [pfaffianSectionTorus_action,←show pfaffianMatrixCharacter pfaffianSectionTorusG pfaffianSectionTorusH =
    pfaffianSectionTorusG.det * pfaffianSectionTorusH.det^2 from rfl,pfaffianSectionTorus_character] at h
  norm_num at h ⊢
  exact h

theorem trace_section_linear (i : Fin 2) (d : ℕ) (hd : 0 < d) (he : ![4,6] i = d)
    (R : Type) [CommRing R] (a : Fin 2 → R) :
    pfaffianInvariantEval (tracePolynomial d) (SectionKernel.pfaffianSection (a 0) (a 1)) =
      ((Matrix.trace (traceMatrix (SectionKernel.pfaffianSection (1:ℤ) 1) ^ d) : ℤ) : R) * a i := by
  subst d
  have h := trace_section_weight _ hd
  have hc := pfaffianWeightedSection_monomial _ i h
  have ht := pfaffianSectionInvariant_eval_linear _ i _ hc (fun _ => (1:ℤ))
  rw [trace_polynomial_eval,Int.cast_id,mul_one] at ht
  rw [ht]
  exact pfaffianSectionInvariant_eval_linear _ i _ hc a


theorem trace_short_section {R : Type} [CommRing R] (A B : R) :
    pfaffianInvariantEval (tracePolynomial 4) (SectionKernel.pfaffianSection A B) = -4085760 * A ∧
    pfaffianInvariantEval (tracePolynomial 6) (SectionKernel.pfaffianSection A B) = -11346739200 * B := by
  have h₄ := trace_section_linear 0 4 (by decide) rfl R ![A,B]
  have h₆ := trace_section_linear 1 6 (by decide) rfl R ![A,B]
  rw [trace_section_four] at h₄
  rw [trace_section_six] at h₆
  exact ⟨by simpa using h₄,by simpa using h₆⟩

end SelmerRank.HigherRecord
