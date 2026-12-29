import SelmerRank.InertiaComparison
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! Approximation of algebraic elements over a completion by images
of algebraic elements over the dense ground field. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Polynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

theorem inertia_approximation {K F E : Type} [Field K] [NormedField F] [NormedField E]
    [Algebra K F] [Algebra K E] [NormedAlgebra F E] [IsScalarTower K F E]
    [Algebra.IsAlgebraic F E] [IsAlgClosed E] (hi : DenseRange (algebraMap K F))
    (i : AlgebraicClosure K →ₐ[K] E) (a : E) :
    ∃ x : AlgebraicClosure K, ‖a-i x‖ < 1 := by
  let f := minpoly F a
  have ha : IsIntegral F a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have fmon : f.Monic := minpoly.monic ha
  have fa0 : f.aeval a = 0 := minpoly.aeval F a
  have fnatdeg0 : f.natDegree ≠ 0 := (minpoly.natDegree_pos ha).ne'
  let δ : ℝ := 1
  have δpos : δ > 0 := one_pos
  have hε : (δ / (max ‖a‖ 1)) ^ f.natDegree / (f.natDegree + 1) > 0 := by positivity
  obtain ⟨g,gmon,gdeg,gcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hi fmon hε
  have hs : ((g.map (algebraMap K F)).map (algebraMap F E)).Splits := by
    rw [Polynomial.map_map,←IsScalarTower.algebraMap_eq K F E,
      show algebraMap K E = i.toRingHom.comp (algebraMap K (AlgebraicClosure K)) from
        RingHom.ext fun x => (i.commutes x).symm,←Polynomial.map_map]
    exact (IsAlgClosed.splits _).map _
  obtain ⟨b,hb,hab⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
    hε fa0 fmon (gmon.map _) (gdeg ▸ (g.natDegree_map _)) gcoeff
    hs
  have he : ‖a-b‖ < δ := by
    rw [←Real.rpow_natCast,←mul_comm_div,div_self,one_mul,
      ←Real.rpow_mul (div_pos δpos (by positivity)).le,mul_inv_cancel₀] at hab
    · simpa [mul_assoc,div_mul_cancel₀ _ (by positivity : (max ‖a‖ 1) > 0).ne'] using hab
    · simp [fnatdeg0]
    · positivity
  rw [Polynomial.aroots_def,Polynomial.map_map,←IsScalarTower.algebraMap_eq K F E,
    show algebraMap K E = i.toRingHom.comp (algebraMap K (AlgebraicClosure K)) from
      RingHom.ext fun x => (i.commutes x).symm,←Polynomial.map_map,
    Splits.roots_map (IsAlgClosed.splits (g.map (algebraMap K (AlgebraicClosure K)))),Multiset.mem_map] at hb
  obtain ⟨x,_,rfl⟩ := hb
  exact ⟨x,he⟩

end SelmerRank.HigherRecord
