import SelmerRank.HigherMattuckChart
import SelmerRank.LocalPolynomialLift

/-! The integral equation in the chart at infinity allows every
parameter of strictly positive order. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open WeierstrassCurve MvPolynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local notation "L" => LocalField v
local notation "φ" => IsLocalRing.residue A
local notation "w" => ValuationSubring.valuation (LocalIntegers v)
variable (W : WeierstrassCurve (LocalIntegers v))
local notation "E" => W.map (ValuationSubring.subtype (LocalIntegers v))
local notation "P" => WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine (W.map (ValuationSubring.subtype (LocalIntegers v))))

theorem formal_chart_lift (t : A) (ht : φ t = 0) :
    ∃ z : A, φ z = 0 ∧ formalCurve (E) t z = 0 := by
  let p : Fin 1 → MvPolynomial (Fin 1) A := fun _ =>
    X 0 + C (W.a₁*t) * X 0 + C W.a₃ * X 0 ^ 2 - C (t^3) -
    C (W.a₂*t^2) * X 0 - C (W.a₄*t) * X 0 ^ 2 - C W.a₆ * X 0 ^ 3
  have h (i : Fin 1) : 0 - eval 0 (p i) ∈ localResidueIdeal v 1 := by
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff]
    simp [p,ht]
  obtain ⟨z,hz,hf⟩ := regularPolynomial_local_lift v p 0 0 h (by
    rw [Matrix.det_fin_one]
    simp [p,ht])
  have hz₀ := hz 0
  rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,Pi.zero_apply,sub_zero] at hz₀
  refine ⟨z 0,hz₀,?_⟩
  have h₀ := congrArg (A).subtype (hf 0)
  simpa [p,formalCurve] using h₀

theorem formal_chart_surjective (hE : (E).IsElliptic) (t : L) (ht : w t < 1) :
    ∃ Q : P, nearOrigin A W Q ∧ reductionParam A W Q = t := by
  by_cases h₀ : t = 0
  · exact ⟨0,nearOrigin_zero A W,h₀.symm⟩
  let u : A := ⟨t,((A).valuation_le_one_iff _).mp ht.le⟩
  have h₁ : φ u = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr ((A).valuation_lt_one_iff _ |>.mpr ht)
  obtain ⟨z,hz,hf⟩ := formal_chart_lift v W u h₁
  have hz₀ : (z:L) ≠ 0 := by
    intro he
    rw [he] at hf
    simp [formalCurve] at hf
    exact h₀ (congrArg (A).subtype hf)
  have hz₁ : w z < 1 := ((A).valuation_lt_one_iff _).mp ((IsLocalRing.residue_eq_zero_iff _).mp hz)
  have hn : (E).toAffine.Nonsingular (t/z) (z:L)⁻¹ := by
    apply Affine.equation_iff_nonsingular.mp
    rw [Affine.equation_iff]
    unfold formalCurve at hf
    change (z:L)+ (E).a₁*t*z + (E).a₃*(z:L)^2-t^3-(E).a₂*t^2*z-(E).a₄*t*(z:L)^2-(E).a₆*(z:L)^3=0 at hf
    field_simp
    linear_combination hf
  refine ⟨.some _ _ hn,fun e => ?_,?_⟩
  · exact (not_le.mpr (((w).val_lt_one_iff hz₀).mp hz₁)) (((A).valuation_le_one_iff _).mpr e.2)
  · rw [reductionParam,div_inv_eq_mul,div_mul_cancel₀ _ hz₀]

end SelmerRank.HigherRecord
