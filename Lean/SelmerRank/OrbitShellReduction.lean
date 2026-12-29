import SelmerRank.ExactOrderShell
import SelmerRank.ShellCalibrationTransfer

set_option autoImplicit false
noncomputable section
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- The two weighted shell sums are approximated by `V` and `r * V`.
The second sum also weights each class by its exact-order Selmer count.
Both errors use the same exponent below 5/6. -/
def ExactOrbitShellCount (F : Family K) (h : FiniteCutoffs F) (m : ℕ) (r : ℝ)
    (U : ℝ → IsoClass K → ℝ) : Prop :=
  ∃ (b C₀ C₁ : ℝ) (V : ℝ → ℝ → ℝ), 0 < b ∧ b < 5/6 ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    (∀ X Z : ℝ, 0 < X → 2 ≤ Z → |shellSum F h U X Z-V X Z| ≤ C₀*Z^b) ∧
    (∀ X Z : ℝ, 0 < X → 2 ≤ Z →
      |shellSum F h (fun X E => U X E*classExactOrderCount m E) X Z-r*V X Z| ≤ C₁*Z^b)

theorem ExactOrbitShellCount.to_increment (hC : LocalConductorInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (hG : GeometricMultiplicationInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5) {r : ℝ}
    (U : ℝ → IsoClass K → ℝ) (hU : ∀ X E, |U X E| ≤ 1)
    (hs : ExactOrbitShellCount ((actualConductorData hC).family negative) h m r U) :
    CommonShellCount ((actualConductorData hC).family negative) h m r U := by
  let W := actualConductorData hC
  let F := W.family negative
  obtain ⟨b,C₀,C₁,V,hb,hb',h₀,h₁,hp,ho⟩ := hs
  have hfin := (uniform_selmer_bounds_of_local_inertia W negative C hf hG
    (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  by_cases h₄ : m=4
  · subst m
    obtain ⟨B,hB,herr⟩ := actualExactOrder_four_shell_error hC hR hI hG C hf negative h U hU
      (ε:=1/12) (by norm_num)
    let c := max b (7/12)
    have hc : c < 5/6 := max_lt hb' (by norm_num)
    refine ⟨c,C₀,C₁+B,V,hb.trans_le (le_max_left _ _),hc,h₀,by positivity,?_,?_⟩
    · intro X Z hX hZ
      exact (hp X Z hX hZ).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)) h₀)
    · intro X Z hX hZ
      let a := shellSum F h (fun X E => U X E*classExactOrderCount 4 E) X Z
      let d := shellSum F h (fun X E => U X E*selmerIncrement F 4 E) X Z
      have hD := herr X Z hX hZ
      change |a-d| ≤ B*Z^(1/2+1/12:ℝ) at hD
      have hO := ho X Z hX hZ
      change |a-r*V X Z| ≤ C₁*Z^b at hO
      change |d-r*V X Z| ≤ _
      have he : d-r*V X Z = (a-r*V X Z)-(a-d) := by ring
      rw [he]
      have hZ' : 1 ≤ Z := by linarith
      calc
        _ ≤ |a-r*V X Z|+|a-d| := abs_sub _ _
        _ ≤ C₁*Z^b+B*Z^(7/12:ℝ) := add_le_add hO (hD.trans_eq (by norm_num))
        _ ≤ _ := by
          rw [add_mul]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ' (le_max_left _ _)) h₁)
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ' (le_max_right _ _)) hB)
  · have hp' : m.Prime := by interval_cases m <;> first | contradiction | decide
    refine ⟨b,C₀,C₁,V,hb,hb',h₀,h₁,hp,?_⟩
    intro X Z hX hZ
    have he : shellSum F h (fun X E => U X E*classExactOrderCount m E) X Z =
        shellSum F h (fun X E => U X E*selmerIncrement F m E) X Z := by
      unfold shellSum
      apply Finset.sum_congr rfl
      intro E _
      let : Finite (SelmerClasses (shortCurve E.out) m) := hfin m (by omega) hm' E
      change U X E*classExactOrderCount m E = U X E*selmerIncrement F m E
      rw [exactOrderCount_increment_prime_actual hC negative m hp' h₄ E]
    rw [← he]
    exact ho X Z hX hZ

end SelmerRank
