import SelmerRank.ActualGeometricMultiplication
import SelmerRank.LocalInertia

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Actual geometric multiplication at each of the levels 1 through 5
now supplies the finite coding and the torsion cardinal used in the field count. -/
theorem actualIndividualSelmer_bound_of_local_inertia (W : WildExponents K)
    (negative : IsoClass K → Bool) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hF : DivisionFiberCondition W) (hI : LocalInertiaCriterion K) (m : ℕ) (hm : 1≤m) (hm5 : m≤5) :
    (∀ E, Finite ((W.family negative).selmer m E)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ E,
        selmerSize (W.family negative) m E ≤ C₀*(W.candidateNorm E:ℝ)^ε := by
  let A := m*(NumberField.discr K).natAbs
  let B := (m^2).factorial
  have hA : 0<A := Nat.mul_pos hm (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  have hcode (E : IsoClass K) : ∃ encode : SelmerClasses (shortCurve E.out) m →
      boundedSupport (Module.finrank ℚ K*B) (A*W.candidateNorm E) × Fin (B^B),
      Function.Injective encode := by
    let : Finite (GeometricTorsion (shortCurve E.out) m) := (actualGeometricMultiplication_small E m hm hm5).2.1
    exact selmer_code_of_ramification _ (m^2) (actualGeometricMultiplication_small E m hm hm5).2.2.le
      (fun c=>supportedDiscriminant_of_local_inertia W hF hI hm hm5 E c)
  choose enc henc using hcode
  exact individual_selmer_of_encoding (W.family negative) C hf m
    (Module.finrank ℚ K*B) A (B^B) hA W.candidateNorm_pos enc henc

theorem actualUniformSelmer_bounds_of_local_inertia (W : WildExponents K)
    (negative : IsoClass K → Bool) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hF : DivisionFiberCondition W) (hI : LocalInertiaCriterion K) :
    (∀ m : ℕ, 1 ≤ m → m ≤ 5 → ∀ E, Finite ((W.family negative).selmer m E)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ m : ℕ, 1 ≤ m → m ≤ 5 → ∀ E,
        selmerSize (W.family negative) m E ≤ C₀*(W.candidateNorm E:ℝ)^ε := by
  have hh (m : ℕ) (hm : 1≤m) (hm5 : m≤5) :=
    actualIndividualSelmer_bound_of_local_inertia W negative C hf hF hI m hm hm5
  refine ⟨fun m hm hm5 => (hh m hm hm5).1,?_⟩
  intro ε hε
  have hC (m : ℕ) : ∃ C₀ : ℝ, 0≤C₀ ∧ (1≤m → m≤5 → ∀ E,
      selmerSize (W.family negative) m E ≤ C₀*(W.candidateNorm E:ℝ)^ε) := by
    by_cases hm : 1≤m ∧ m≤5
    · obtain ⟨c,hc,hbound⟩ := (hh m hm.1 hm.2).2 ε hε
      exact ⟨c,hc,fun _ _ => hbound⟩
    · exact ⟨0,le_rfl,fun h1 h2 => (hm ⟨h1,h2⟩).elim⟩
  choose b hb hbound using hC
  refine ⟨∑ m∈Finset.range 6,b m,Finset.sum_nonneg (fun _ _=>hb _),?_⟩
  intro m hm hm5 E
  apply (hbound m hm hm5 E).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Finset.single_le_sum (fun i _=>hb i) (Finset.mem_range.mpr (by omega))

end SelmerRank
