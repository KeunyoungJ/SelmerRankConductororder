import SelmerRank.IncrementRank
import SelmerRank.WeightedRawSample

set_option autoImplicit false
noncomputable section
open Filter Asymptotics
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem conductor_le_height (hC : LocalConductorInput K) (E : IsoClass K) :
    ((actualConductorData hC).candidateNorm E : ℝ) ≤
      (496:ℝ)^Module.finrank ℚ K * correctedHeight E := by
  rw [conductor_eq_height_div_quotient]
  apply (div_le_self (mul_nonneg (by linarith [correctedHeight_one_le E]) (classArchRatio_bounds E).1.le) (by exact_mod_cast conductorQuotient_norm_pos hC E)).trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (classArchRatio_bounds E).2 (by linarith [correctedHeight_one_le E])

variable (F : Family K) (h : FiniteCutoffs F)
def shellSum (f : ℝ → IsoClass K → ℝ) (X Z : ℝ) : ℝ :=
  ∑ E ∈ (centralSample F h correctedHeight X (2*Z)).filter
    (fun E => Z ≤ correctedHeight E), f X E

theorem shellSum_sub (f g : ℝ → IsoClass K → ℝ) (X Z : ℝ) :
    shellSum F h (fun X E => f X E-g X E) X Z =
      shellSum F h f X Z-shellSum F h g X Z := Finset.sum_sub_distrib _ _

theorem shellSum_const_mul (r : ℝ) (f : ℝ → IsoClass K → ℝ) (X Z : ℝ) :
    shellSum F h (fun X E => r*f X E) X Z = r*shellSum F h f X Z :=
  (Finset.mul_sum _ _ _).symm

/-- Large height estimates extend to all positive Z using a finite height
sample and a uniform pointwise bound on the test. -/
theorem shellSaving_of_large {b C M : ℝ} (hb : 0 < b) (hb' : b < 5/6)
    (hC : 0 ≤ C) (hM : 0 < M) (hNH : ∀ E, (F.norm E:ℝ) ≤ M*correctedHeight E)
    (f : ℝ → IsoClass K → ℝ) (w : IsoClass K → ℝ)
    (hw : ∀ X E, |f X E| ≤ w E)
    (hs : ∀ X Z : ℝ, 0 < X → 2 ≤ Z → |shellSum F h f X Z| ≤ C*Z^b) :
    ShellSaving F h f := by
  let B := ∑ E ∈ sample F h (4*M+1), w E
  have hw0 E : 0 ≤ w E := (abs_nonneg (f 0 E)).trans (hw 0 E)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun E _ => hw0 E)
  refine ⟨b,hb,hb',C+B*2^b,by positivity,fun X Z hX hZ => ?_⟩
  rw [regularTestSum_shell F h f X Z hZ]
  change |shellSum F h f X Z| ≤ _
  by_cases hlarge : 2 ≤ Z
  · exact (hs X Z hX hlarge).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ B*2^b)) (by positivity))
  by_cases hsmall : 2*Z ≤ 1
  · have he : (centralSample F h correctedHeight X (2*Z)).filter
        (fun E => Z ≤ correctedHeight E) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro E he
      have hh := ((Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2).2
      linarith [correctedHeight_one_le E]
    rw [shellSum,he,Finset.sum_empty,abs_zero]
    positivity
  have hsubset : (centralSample F h correctedHeight X (2*Z)).filter
      (fun E => Z ≤ correctedHeight E) ⊆ sample F h (4*M+1) := by
    intro E he
    have hh := ((Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2).2
    rw [sample,Set.Finite.mem_toFinset]
    change (F.norm E:ℝ) < _
    nlinarith [hNH E]
  calc
    |shellSum F h f X Z| ≤ ∑ E ∈ (centralSample F h correctedHeight X (2*Z)).filter
        (fun E => Z ≤ correctedHeight E), |f X E| := Finset.abs_sum_le_sum_abs ..
    _ ≤ B := (Finset.sum_le_sum (fun E _ => hw X E)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun E _ _ => hw0 E))
    _ ≤ (C+B*2^b)*Z^b := by
      have hp : 1 ≤ (2:ℝ)^b * Z^b := by
        rw [← Real.mul_rpow (by norm_num) hZ.le]
        exact Real.one_le_rpow (by linarith) hb.le
      calc
        B = B*1 := by ring
        _ ≤ B*((2:ℝ)^b*Z^b) := mul_le_mul_of_nonneg_left hp hB
        _ ≤ _ := by nlinarith [mul_nonneg hC (Real.rpow_nonneg hZ.le b)]

/-- Two counts using one volume give the required centered shell error,
with uniform constants on the entire range X>0, Z≥2. -/
theorem shellComparison_of_two_counts (m : ℕ) (r b C₀ C₁ : ℝ)
    (hb : 0 < b) (hb' : b < 5/6) (hc0 : 0 ≤ C₀) (hc1 : 0 ≤ C₁)
    (M : ℝ) (hM : 0 < M) (hNH : ∀ E, (F.norm E:ℝ) ≤ M*correctedHeight E)
    (U : ℝ → IsoClass K → ℝ) (hU : ∀ X E, |U X E| ≤ 1)
    (V : ℝ → ℝ → ℝ)
    (hp : ∀ X Z : ℝ, 0 < X → 2 ≤ Z → |shellSum F h U X Z-V X Z| ≤ C₀*Z^b)
    (ho : ∀ X Z : ℝ, 0 < X → 2 ≤ Z →
      |shellSum F h (fun X E => U X E*selmerIncrement F m E) X Z-r*V X Z| ≤ C₁*Z^b) :
    ShellSaving F h (testedIncrement F m r U) := by
  apply shellSaving_of_large F h hb hb' (C:=C₁+|r| * C₀) (by positivity) hM hNH _
    (fun E => |selmerIncrement F m E-r|)
  · intro X E
    unfold testedIncrement
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hU X E)
  · intro X Z hX hZ
    have he : testedIncrement F m r U = fun X E =>
        U X E*selmerIncrement F m E-r*U X E := by ext X E; unfold testedIncrement; ring
    rw [he,shellSum_sub,shellSum_const_mul]
    calc
      _ = |(shellSum F h (fun X E => U X E*selmerIncrement F m E) X Z-r*V X Z) -
          r*(shellSum F h U X Z-V X Z)| := by congr 1; ring
      _ ≤ _ := by
        apply (abs_sub _ _).trans
        rw [abs_mul,add_mul]
        rw [mul_assoc]
        exact add_le_add (ho X Z hX hZ) (mul_le_mul_of_nonneg_left (hp X Z hX hZ) (abs_nonneg _))

end SelmerRank
