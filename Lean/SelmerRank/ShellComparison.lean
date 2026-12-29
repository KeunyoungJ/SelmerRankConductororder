import SelmerRank.CentralIncrements

/-! A shell error for the difference of two counts. The height exponent
and implicit constant are fixed before the conductor cutoff X is chosen.
A single fixed cell may have its own exponent and constant. -/

set_option autoImplicit false
noncomputable section
open Filter Asymptotics
open scoped Topology Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (F : Family K) (h : FiniteCutoffs F)

def regularTestSum (f : ℝ → IsoClass K → ℝ) (X Z : ℝ) : ℝ :=
  ∑ E ∈ centralSample F h correctedHeight X Z, f X E

/-- The difference is exactly the half-open shell [Z,2Z). -/
def ShellSaving (f : ℝ → IsoClass K → ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ b < 5/6 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ X Z : ℝ, 0 < X → 0 < Z →
    |regularTestSum F h f X (2*Z) - regularTestSum F h f X Z| ≤ C*Z^b

theorem regularTestSum_shell (f : ℝ → IsoClass K → ℝ) (X Z : ℝ) (hZ : 0 < Z) :
    regularTestSum F h f X (2*Z) - regularTestSum F h f X Z =
      ∑ E ∈ (centralSample F h correctedHeight X (2*Z)).filter
        (fun E => Z ≤ correctedHeight E), f X E := by
  let T := centralSample F h correctedHeight X (2*Z)
  have he : T.filter (fun E => ¬ Z ≤ correctedHeight E) = centralSample F h correctedHeight X Z := by
    ext E
    simp only [T,centralSample,Finset.mem_filter,not_le]
    grind
  have hs := Finset.sum_filter_add_sum_filter_not T (fun E => Z ≤ correctedHeight E) (f X)
  rw [he] at hs
  exact sub_eq_of_eq_add hs.symm

/-- Halving from the actual endpoint leaves no loss in the exponent.
The base case uses the proved lower bound H₀ ≥ 1. -/
theorem ShellSaving.cumulative {f : ℝ → IsoClass K → ℝ} (hs : ShellSaving F h f) :
    ∃ b : ℝ, 0 < b ∧ b < 5/6 ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ X Z : ℝ, 0 < X → 0 < Z →
      |regularTestSum F h f X Z| ≤ A*Z^b := by
  obtain ⟨b,hb,hb',C,hC,hc⟩ := hs
  have htwo : 1 < (2:ℝ)^b := Real.one_lt_rpow (by norm_num) hb
  let A := C/((2:ℝ)^b-1)
  have hA : 0 ≤ A := div_nonneg hC (by linarith)
  have hAC : C+A = A*(2:ℝ)^b := by
    have he : A*((2:ℝ)^b-1) = C := div_mul_cancel₀ C (by linarith)
    linarith
  refine ⟨b,hb,hb',A,hA,?_⟩
  intro X Z hX hZ
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt Z (by norm_num : (1:ℝ) < 2)
  induction n generalizing Z with
  | zero =>
    rw [pow_zero] at hn
    have he : centralSample F h correctedHeight X Z = ∅ := by
      ext E
      simp only [centralSample,Finset.mem_filter,Finset.notMem_empty,iff_false]
      exact fun hE => (not_lt.mpr (correctedHeight_one_le E)) (hE.2.2.trans hn)
    rw [regularTestSum,he,Finset.sum_empty,abs_zero]
    positivity
  | succ n ih =>
    rw [pow_succ] at hn
    have hhalf : 0 < Z/2 := by positivity
    have hi := ih (Z/2) hhalf ((div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr hn)
    have hd := hc X (Z/2) hX hhalf
    rw [mul_div_cancel₀ Z (by norm_num : (2:ℝ) ≠ 0)] at hd
    calc
      _ ≤ |regularTestSum F h f X Z - regularTestSum F h f X (Z/2)| +
          |regularTestSum F h f X (Z/2)| := by
        simpa using abs_add_le (regularTestSum F h f X Z - regularTestSum F h f X (Z/2))
          (regularTestSum F h f X (Z/2))
      _ ≤ C*(Z/2)^b+A*(Z/2)^b := add_le_add hd hi
      _ = A*Z^b := by
        rw [← add_mul,hAC,mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hhalf.le,
          mul_div_cancel₀ Z (by norm_num : (2:ℝ) ≠ 0)]

theorem ShellSaving.moving {f : ℝ → IsoClass K → ℝ} (hs : ShellSaving F h f) :
    ∃ γ d : ℝ, 0 < γ ∧ γ < 1/4 ∧ 0 < d ∧
      (fun X => regularTestSum F h f X (X^(1+γ))) =O[atTop] fun X : ℝ => X^(5/6-d) := by
  obtain ⟨b,hb,hb',A,_,ha⟩ := hs.cumulative F h
  let γ := min (1/8) ((5/6-b)/2)
  have hγ : 0 < γ := lt_min (by norm_num) (by linarith)
  have hγ₁ : γ ≤ 1/8 := min_le_left _ _
  have hγ₂ : γ ≤ (5/6-b)/2 := min_le_right _ _
  have hd : 0 < 5/6 - (1+γ)*b := by nlinarith
  refine ⟨γ,_,hγ,by linarith,hd,IsBigO.of_bound A ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity),sub_sub_cancel,Real.rpow_mul hX.le]
  exact ha X _ hX (by positivity)

end SelmerRank
