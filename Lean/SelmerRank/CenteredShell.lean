import SelmerRank.ContentShellTransfer

/-! Allow cancellation among content classes. Compare to the
actual raw pair sum with the same weight and both strict cutoffs.
Only a uniform estimate for sufficiently large Z is required. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open NumberField Filter SelmerRank.ContentShell
open scoped Classical NumberField Topology

namespace SelmerRank.Centered
section Estimates
variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)

def rawDifference (m : ℕ) (r : ℝ) (U : ℝ → IsoClass K → ℝ) (X Z : ℝ) : ℝ :=
  letI : Fintype (ClassGroup (𝓞 K)) := Fintype.ofFinite _
  let w := fun E => exactWeight m U X E - r * U X E
  let A := fun c t => ∑ p ∈ exactRawSample hC (chosenContent c) X t, w (pairClass p)
  ∑ c, (A c (2*Z) - A c Z)

def Comparison (m : ℕ) (r : ℝ) (U : ℝ → IsoClass K → ℝ) : Prop :=
  ∃ b C Z₀ : ℝ, 0 < b ∧ b < 5/6 ∧ 0 ≤ C ∧ 2 ≤ Z₀ ∧
    ∀ X Z : ℝ, 0 < X → Z₀ ≤ Z → |rawDifference hC m r U X Z| ≤ C*Z^b

variable (negative : IsoClass K → Bool)
local notation "F" => WildExponents.family (actualConductorData hC) negative

theorem raw_eq (h : FiniteCutoffs F) (m : ℕ) (r : ℝ)
    (U : ℝ → IsoClass K → ℝ) (X Z : ℝ) (hZ : 0 < Z) :
    torsionFreeOrbitShell F h m U X Z - r * shellSum F h U X Z =
      2/(Units.torsionOrder K:ℝ)*rawDifference hC m r U X Z := by
  have hh := exactRawShell_weighted hC negative h X Z hZ
    (fun E => exactWeight m U X E - r*U X E)
  change 2 * rawDifference hC m r U X Z = (Units.torsionOrder K:ℝ) * _ at hh
  have hw : 0 < (Units.torsionOrder K:ℝ) := by
    unfold Units.torsionOrder
    exact_mod_cast Nat.card_pos (α:=Units.torsion K)
  rw [div_mul_eq_mul_div,hh,mul_div_cancel_left₀ _ hw.ne']
  unfold torsionFreeOrbitShell shellSum exactWeight
  rw [Finset.sum_sub_distrib,Finset.mul_sum]

/-- The finite sample depends on Z₀ alone. In particular X is unbounded. -/
theorem comparison_all (h : FiniteCutoffs F) {m : ℕ} {r : ℝ}
    {U : ℝ → IsoClass K → ℝ} (hU : ∀ X E, |U X E| ≤ 1) (hc : Comparison hC m r U) :
    ShellApprox (torsionFreeOrbitShell F h m U) (fun X Z => r * shellSum F h U X Z) := by
  obtain ⟨b,C,Z₀,hb,hb',hC₀,hZ₀,hc⟩ := hc
  let M := (496:ℝ)^Module.finrank ℚ K
  let T := heightSample F h M (2*Z₀)
  let w := fun E : IsoClass K => |classExactOrderCount m E| + |r|
  let B := ∑ E ∈ T, w E
  have hw (E : IsoClass K) : 0 ≤ w E := by dsimp [w]; positivity
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => hw i)
  let u := 2/(Units.torsionOrder K:ℝ)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  refine ⟨b,u*C+B,hb,hb',by positivity,?_⟩
  intro X Z hX hZ
  rw [add_mul]
  by_cases hz : Z₀ ≤ Z
  · rw [raw_eq hC negative h m r U X Z (by linarith),abs_mul,abs_of_nonneg hu,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hc X Z hX hz) hu).trans (le_add_of_nonneg_right (by positivity))
  · let V := (centralSample F h correctedHeight X (2*Z)).filter (fun E => Z ≤ correctedHeight E)
    have hsub : V ⊆ T := by
      intro E he
      obtain ⟨he,_⟩ := Finset.mem_filter.mp he
      have hE := (Finset.mem_filter.mp he).2.2
      exact (heightSample_mem F h M (by dsimp [M]; positivity) (conductor_le_height hC)
        (by linarith) E).mpr (by linarith)
    refine le_trans (b:=B) ?_ (le_add_of_nonneg_of_le (by positivity)
      (le_mul_of_one_le_right hB (Real.one_le_rpow (by linarith) hb.le)))
    unfold torsionFreeOrbitShell shellSum
    dsimp only
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine le_trans (b:=∑ E ∈ V, w E) (Finset.sum_le_sum ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun E _ _ => hw E))
    intro E _
    apply (abs_sub _ _).trans
    apply add_le_add
    · split
      · rw [abs_zero]; exact abs_nonneg _
      · rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hU X E)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hU X E)

theorem transfer (h : FiniteCutoffs F) {m : ℕ} {r : ℝ}
    {U : ℝ → IsoClass K → ℝ} {V : ℝ → ℝ → ℝ} (hU : ∀ X E, |U X E| ≤ 1)
    (hc : Comparison hC m r U) (hv : ShellApprox (shellSum F h U) V) :
    ShellApprox (torsionFreeOrbitShell F h m U) (fun X Z => r * V X Z) := by
  obtain ⟨b,C,hb,hb',hC₀,he⟩ := comparison_all hC negative h hU hc
  apply ShellApprox.transfer (B:=fun X Z => r * shellSum F h U X Z) hb hb' hC₀ he
  obtain ⟨d,D,hd,hd',hD,hv⟩ := hv
  refine ⟨d,|r| * D,hd,hd',by positivity,fun X Z hX hZ => ?_⟩
  rw [←mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hv X Z hX hZ) (abs_nonneg _)

abbrev UnitComparison (m : ℕ) (r : ℝ) := Comparison hC m r (fun _ _ => 1)

theorem unit (h : FiniteCutoffs F) (hBW : BarroeroWidmerInput)
    (hV : OpenAITheoremAForFixedExtension K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) {m : ℕ} {r : ℝ} (hu : UnitComparison hC m r) :
    TorsionFreeUnitOrbitEstimate hC negative h m r :=
  transfer hC negative h (U:=fun _ _ => 1) (fun _ _ => by norm_num) hu
    (unitPairShell_approx hC negative hBW hV hS hP h)

variable {hC} (R : LocalRootNumberInput hC) (H : HilbertInput K)

abbrev CellComparison (m : ℕ) (r : ℝ) :=
  ∀ Γ (i : CellIndex H Γ), Comparison hC m r (fun X E => ind (actualCellInside R H Γ i X E))

theorem cell (h : FiniteCutoffs (rootFamily R)) (hBW : BarroeroWidmerInput)
    (hV : OpenAITheoremAForFixedExtension K) (hR : LocalRootStability R)
    {m : ℕ} {r : ℝ} (hc : CellComparison R H m r) (Γ : FiniteTwistGroup K)
    (i : CellIndex H Γ) : TorsionFreeCellOrbitEstimate R H Γ i h m r := by
  refine transfer hC (rootNegative R) h ?_ (hc Γ i) (cellPairShell_approx R H hR Γ i hBW hV h)
  intro X E
  unfold ind
  split <;> norm_num



end Estimates

variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)
variable (hBW : BarroeroWidmerInput) (hA : ClosedPointSupportBound K)
    (hP : PotentiallyMultiplicativeInput hC) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)

include hBW hP hred hI hf in
theorem calibrated (negative : IsoClass K → Bool) (hS : LocalConductorStability hC)
    {m : ℕ} {r : ℝ} (hm : 2 ≤ m) (hm' : m ≤ 5) (ho : UnitComparison hC m r)
    (ht : Calibration ((actualConductorData hC).family negative)
      (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative) m r) :
    r = (m:ℝ) ∧ HeightIncrementLimit ((actualConductorData hC).family negative)
      (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative) m :=
  ContentShell.calibrated_of_unit hC hBW hA hP hred hI C hf negative hS hm hm'
    (unit hC negative _ hBW (fixedExtension_of_supportBound hA) hS hP ho) ht

include hBW hP hred hI hf in
theorem mean (negative : IsoClass K → Bool) (hS : LocalConductorStability hC)
    (r : ℕ → ℝ) (ho : ∀ m, 2 ≤ m → m ≤ 5 → UnitComparison hC m (r m))
    (ht : ∀ m, 2 ≤ m → m ≤ 5 → Calibration ((actualConductorData hC).family negative)
      (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative) m (r m)) :
    MeanGoal ((actualConductorData hC).family negative) :=
  actualMeanGoal_of_torsionFree_orbits_actualMultiplication hC negative hBW hA hS hP hred hI C hf r
    (fun m hm hm' => unit hC negative _ hBW (fixedExtension_of_supportBound hA) hS hP (ho m hm hm'))
    (fun m hm hm' => (calibrated hC hBW hA hP hred hI C hf negative hS hm hm' (ho m hm hm') (ht m hm hm')).2)

end SelmerRank.Centered
