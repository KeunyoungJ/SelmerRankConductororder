import SelmerRank.ClosedPointSupportBound

/-!
The local normalizations in OpenAI/math, commit
25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean
(FinPlace.deg, FinPlace.abv, Place.weight).
The finite-place absolute value is the Mathlib value to the reciprocal
local degree. The absolute projective height uses local-degree weights.
-/

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] {I : Type} [Finite I]

def finitePlaceAbsoluteDegree (v : FinitePrime K) : ℕ :=
  v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ

theorem finitePlaceAbsoluteDegree_pos (v : FinitePrime K) :
    0 < finitePlaceAbsoluteDegree v := by
  exact Nat.mul_pos (Ideal.ramificationIdx_pos ..) (Ideal.inertiaDeg_pos ..)

def finiteAbsoluteVectorMax (v : FinitePrime K) (x : I → K) : ℝ :=
  ⨆ i, (FinitePlace.equivHeightOneSpectrum.symm v (x i))^((finitePlaceAbsoluteDegree v:ℝ)⁻¹)

theorem finiteAbsoluteVectorMax_eq (v : FinitePrime K) {x : I → K} (hx : x ≠ 0) :
    finiteAbsoluteVectorMax v x = (finiteVectorMax v x)^((finitePlaceAbsoluteDegree v:ℝ)⁻¹) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  let : Nonempty I := ⟨i⟩
  let f : I → ℝ := fun j => FinitePlace.equivHeightOneSpectrum.symm v (x j)
  change (⨆ j, (f j)^((finitePlaceAbsoluteDegree v:ℝ)⁻¹)) =
    (⨆ j, f j)^((finitePlaceAbsoluteDegree v:ℝ)⁻¹)
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f:=f)
  refine le_antisymm (ciSup_le fun a => ?_) ?_
  · exact Real.rpow_le_rpow ((FinitePlace.equivHeightOneSpectrum.symm v).val.nonneg _)
      (Finite.le_ciSup_of_le a le_rfl) (by positivity)
  · rw [← hj]
    exact Finite.le_ciSup_of_le j le_rfl

theorem finiteAbsoluteVectorLog_eq (v : FinitePrime K) {x : I → K} (hx : x ≠ 0) :
    (finitePlaceAbsoluteDegree v:ℝ)/Module.finrank ℚ K *
      Real.log (finiteAbsoluteVectorMax v x) =
      Real.log (finiteVectorMax v x)/Module.finrank ℚ K := by
  rw [finiteAbsoluteVectorMax_eq v hx,Real.log_rpow (finiteVectorMax_pos v hx)]
  have hdeg : (finitePlaceAbsoluteDegree v:ℝ) ≠ 0 := by exact_mod_cast (finitePlaceAbsoluteDegree_pos v).ne'
  have hn : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp

theorem logHeight_absolutePlaceFormula {x : I → K} (hx : x ≠ 0) :
    Height.logHeight x / Module.finrank ℚ K =
      (∑ v : InfinitePlace K, ((v.mult:ℝ)/Module.finrank ℚ K)*Real.log (archVectorMax v x)) +
      ∑ᶠ v : FinitePrime K, ((finitePlaceAbsoluteDegree v:ℝ)/Module.finrank ℚ K)*
        Real.log (finiteAbsoluteVectorMax v x) := by
  rw [logHeight_places hx,add_div]
  congr 1
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    ring
  · simp_rw [finiteAbsoluteVectorLog_eq _ hx]
    simp_rw [div_eq_mul_inv]
    rw [finsum_mul]

end SelmerRank
