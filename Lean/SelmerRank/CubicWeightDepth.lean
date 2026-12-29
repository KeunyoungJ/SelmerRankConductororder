import SelmerRank.CubicPrecisionRecord
import SelmerRank.PairLocalData

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option Elab.async false
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v

namespace IntegralInvariantDiscriminant
variable {n e : ℕ} {D : HomogeneousDiscriminant n e} (I : IntegralInvariantDiscriminant D)

/-- The two integral invariants are divisible by the 4m-th and 6m-th powers
of a uniformizer, respectively. Either coordinate may vanish. -/
def localVectorDepth (m : ℕ) (x : Fin (n+1) → A) : Prop :=
  I.evalA x ∈ localResidueIdeal v (4*m) ∧ I.evalB x ∈ localResidueIdeal v (6*m)

theorem localVectorDepth_order (m : ℕ) (x : Fin (n+1) → A)
    (hx : D.eval x ≠ 0) (h : I.localVectorDepth v m x) :
    12*m ≤ localNatOrder v (D.eval x) := by
  have hA : (I.evalA x)^3 ∈ localResidueIdeal v (12*m) := by
    change localValuation v (((I.evalA x : A) : LocalField v)^3) ≤ residueThreshold (12*m)
    rw [map_pow,show 12*m = 3*(4*m) by omega,←residueThreshold_pow]
    exact pow_le_pow_left' h.1 3
  have hB : (I.evalB x)^2 ∈ localResidueIdeal v (12*m) := by
    change localValuation v (((I.evalB x : A) : LocalField v)^2) ≤ residueThreshold (12*m)
    rw [map_pow,show 12*m = 2*(6*m) by omega,←residueThreshold_pow]
    exact pow_le_pow_left' h.2 2
  apply ((localResidueIdeal_iff v _ _).mp _).resolve_left hx
  rw [I.eval_formula]
  exact Ideal.mul_mem_left _ _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hA)
    (Ideal.mul_mem_left _ _ hB))

/-- The order of the actual polynomial already bounds every relevant
content threshold. This is uniform in the prescribed content. -/
theorem localVectorDepth_congruent (m : ℕ) (x y : Fin (n+1) → A)
    (hx : D.eval x ≠ 0) (hy : D.eval y ≠ 0)
    (ho : localNatOrder v (D.eval y) = localNatOrder v (D.eval x))
    (j : ℕ) (hj : localNatOrder v (D.eval x) ≤ j) (he : localVectorCongruent v x y j) :
    I.localVectorDepth v m x ↔ I.localVectorDepth v m y := by
  by_cases hl : 12*m ≤ localNatOrder v (D.eval x)
  · have hcon (t : ℕ) (ht : t ≤ j) :
        (fun i => Ideal.Quotient.mk (localResidueIdeal v t) (x i)) =
          fun i => Ideal.Quotient.mk (localResidueIdeal v t) (y i) := by
      funext i
      exact Ideal.Quotient.eq.mpr (localResidueIdeal_mono v ht (he i))
    unfold localVectorDepth
    apply and_congr
    · rw [←Ideal.Quotient.eq_zero_iff_mem,←Ideal.Quotient.eq_zero_iff_mem,
        I.evalA_map,I.evalA_map,hcon (4*m) (by omega)]
    · rw [←Ideal.Quotient.eq_zero_iff_mem,←Ideal.Quotient.eq_zero_iff_mem,
        I.evalB_map,I.evalB_map,hcon (6*m) (by omega)]
  · exact iff_of_false (fun h => hl (I.localVectorDepth_order v m x hx h))
      (fun h => hl ((I.localVectorDepth_order v m y hy h).trans_eq ho))

end IntegralInvariantDiscriminant

end SelmerRank
