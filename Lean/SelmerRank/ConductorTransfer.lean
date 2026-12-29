import SelmerRank.MomentKey
import SelmerRank.LocalInertia
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

/-!
Checked endpoints for H Theorem 1.1. All local comparisons, the geometric
and inertia assertions, both summability statements and the central counts
remain explicit. The root-number parameter is unused in the mean.
-/

set_option autoImplicit false
noncomputable section
open Filter Asymptotics WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- Good reduction is an existence statement about a local equation.
Mathlib's HasGoodReduction requires the equation itself to be minimal. -/
def GoodAt (v : FinitePrime K) (W : WeierstrassCurve K) : Prop :=
  ∃ C : VariableChange (v.adicCompletion K),
    HasGoodReduction (v.adicCompletionIntegers K) (C • (W⁄(v.adicCompletion K)))

theorem goodAt_variableChange (v : FinitePrime K) (W : WeierstrassCurve K)
    (C : VariableChange K) : GoodAt v (C • W) ↔ GoodAt v W := by
  let D := C.map (algebraMap K (v.adicCompletion K))
  have hmap : (C • W)⁄(v.adicCompletion K) = D • (W⁄(v.adicCompletion K)) :=
    (map_variableChange W C _).symm
  unfold GoodAt
  rw [hmap]
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B*D, by rwa [mul_smul]⟩
  · rintro ⟨B,hB⟩
    exact ⟨B*D⁻¹, by rwa [mul_smul,inv_smul_smul]⟩

theorem goodAt_out_iff (v : FinitePrime K) (p : Pair K) :
    GoodAt v (shortCurve (Quotient.mk (scale K 2) p).out) ↔ GoodAt v (shortCurve p) := by
  obtain ⟨C,hC⟩ := (short_equiv_iff _ _).mpr (Quotient.exact
    (Quotient.out_eq (Quotient.mk (scale K 2) p)))
  rw [← hC, goodAt_variableChange]

/-- The local geometric obligation has no dependence on the chosen conductor. -/
def GoodDivisionFibers (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (m : ℕ), 0 < m → m ≤ 5 → ∀ (v : FinitePrime K), (m : 𝓞 K) ∉ v.asIdeal →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic], GoodAt v W →
      ∀ (A : AboveCompletion v) (σ : A.val.inertiaSubgroup (v.adicCompletion K)),
        FixesDivisionFibers (L := v.adicCompletion K) W m σ.val.val

theorem divisionFiberCondition_of_goodAt (W : WildExponents K)
    (hgood : ∀ E v, W.exponent E v = 0 → GoodAt v (shortCurve E.out))
    (hdiv : GoodDivisionFibers K) : DivisionFiberCondition W :=
  fun m hm hm5 E v hmv hv => hdiv m hm hm5 v hmv _ (hgood E v hv)

variable (F : Family K)

def axisMoment (s : ℝ) (E : IsoClass K) : ℝ :=
  if regularClass E = false then 1 / (F.norm E : ℝ)^s else 0

theorem axisSet_finite_of_summable {s : ℝ} (hs : 0 < s)
    (hn : ∀ E, 0 < F.norm E) (ha : Summable (axisMoment F s)) (X : ℝ) :
    (axisSet F X).Finite := by
  let Y := max X 1
  have hy : 0 < Y := zero_lt_one.trans_le (le_max_right _ _)
  apply (eventually_cofinite.mp (ha.tendsto_cofinite_zero.eventually_lt_const
    (by positivity : 0 < 1 / Y^s))).subset
  rintro E ⟨he,hreg⟩
  change ¬ axisMoment F s E < _
  rw [axisMoment, ite_eq_left hreg, not_lt]
  have hn' : 0 < (F.norm E : ℝ) := by exact_mod_cast hn E
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn' _)
    (Real.rpow_le_rpow hn'.le (he.le.trans (le_max_left X 1)) hs.le)

theorem axisSample_isBigO_of_summable (h : FiniteCutoffs F) {s : ℝ} (hs : 0 < s)
    (hn : ∀ E, 0 < F.norm E) (ha : Summable (axisMoment F s)) :
    (fun X => ((axisSample F h X).card : ℝ)) =O[atTop] fun X : ℝ => X^s := by
  refine isBigO_iff.mpr ⟨∑' E, axisMoment F s E, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hx
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← div_le_iff₀ (Real.rpow_pos_of_pos hx _)]
  calc
    _ = ∑ _E ∈ axisSample F h X, 1 / X^s := by simp [div_eq_mul_inv]
    _ ≤ ∑ E ∈ axisSample F h X, axisMoment F s E := by
      apply Finset.sum_le_sum
      intro E he
      simp only [axisSample, Finset.mem_filter, sample, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at he
      rw [axisMoment, ite_eq_left he.2]
      have hn' : 0 < (F.norm E : ℝ) := by exact_mod_cast hn E
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn' _)
        (Real.rpow_le_rpow hn'.le he.1.le hs.le)
    _ ≤ _ := ha.sum_le_tsum _ (fun E _ => by unfold axisMoment; split <;> positivity)

namespace WildExponents

variable (W : WildExponents K) (negative : IsoClass K → Bool)

theorem finiteCutoffs_of_two_series {s t : ℝ} (hs : 1 < s) (ht : 0 < t)
    (hM : Summable (heightMoment (W.family negative) correctedHeight s))
    (hA : Summable (axisMoment (W.family negative) t)) :
    FiniteCutoffs (W.family negative) :=
  W.finiteCutoffs_of_correctedHeight negative hs hM
    (axisSet_finite_of_summable _ ht W.candidateNorm_pos hA)

/-- Only one pair of exponents is needed once the central range is fixed. -/
theorem meanGoal_of_local_and_central (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hG : GeometricMultiplicationInput K)
    (hgood : ∀ E v, W.exponent E v = 0 → GoodAt v (shortCurve E.out))
    (hdiv : GoodDivisionFibers K) (hI : LocalInertiaCriterion K)
    {γ ε c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hγ : 0 < γ) (hγ' : γ < 1/4)
    (he : 0 < ε) (he' : ε < γ/24)
    (hM : Summable (heightMoment (W.family negative) correctedHeight (1+ε)))
    (hA : Summable (axisMoment (W.family negative) (1/2+ε)))
    (hcentral : ∀ h : FiniteCutoffs (W.family negative), ∀ m : ℕ, 1 ≤ m → m ≤ 5 →
      CountEstimate (fun X => ∑ E ∈ centralSample (W.family negative) h correctedHeight X (X^(1+γ)),
        selmerSize (W.family negative) m E) c δ (meanCoefficient m)) :
    MeanGoal (W.family negative) := by
  have ht : 0 < 1/2 + ε := by linarith
  have h := W.finiteCutoffs_of_two_series negative (by linarith : 1 < 1+ε) ht hM hA
  obtain ⟨hfinite, hb⟩ := uniform_selmer_bounds_of_local_inertia W negative C hf hG
    (divisionFiberCondition_of_goodAt W hgood hdiv) hI
  obtain ⟨C₀, hC₀, hbound⟩ := hb ε he
  exact meanGoal_of_central _ h correctedHeight
    (fun E => zero_le_one.trans (correctedHeight_one_le E)) W.candidateNorm_pos
    he.le hC₀ hc hγ he' hγ' hδ (fun m hm => hfinite m (by omega))
    (selmerPointFamily_one _ _) hbound hM
    (axisSample_isBigO_of_summable _ h ht W.candidateNorm_pos hA) (hcentral h)

end WildExponents
end SelmerRank
