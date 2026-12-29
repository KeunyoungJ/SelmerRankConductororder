import SelmerRank.CellOrbitTransfer

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def torsionFreeOrbitShell (F : Family K) (h : FiniteCutoffs F) (m : ℕ)
    (U : ℝ → IsoClass K → ℝ) (X Z : ℝ) : ℝ :=
  shellSum F h (fun X E => if rationalTorsionException m E then 0 else U X E*classExactOrderCount m E) X Z

theorem exactOrder_torsionFree_shell_error (hC : LocalConductorInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (hG : GeometricMultiplicationInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (U : ℝ → IsoClass K → ℝ) (hU : ∀ X E, |U X E| ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X Z : ℝ, 0 < X → 2 ≤ Z →
      |shellSum ((actualConductorData hC).family negative) h (fun X E => U X E*classExactOrderCount m E) X Z -
        torsionFreeOrbitShell ((actualConductorData hC).family negative) h m U X Z| ≤ B*Z^(7/12:ℝ) := by
  let W := actualConductorData hC
  let F := W.family negative
  let M := (496:ℝ)^Module.finrank ℚ K
  have hM : 0 < M := by positivity
  have hfin := (uniform_selmer_bounds_of_local_inertia W negative C hf hG
    (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  obtain ⟨B,hB,hb⟩ := heightTorsion_weighted hC hR hI hG C hf negative h
    hm hm' (j:=m) (by omega) hm' (ε:=1/12) (by norm_num)
  refine ⟨B*2^(7/12:ℝ),by positivity,fun X Z _ hZ => ?_⟩
  let T := (centralSample F h correctedHeight X (2*Z)).filter (fun E => Z ≤ correctedHeight E)
  let S := T.filter (rationalTorsionException m)
  let V := heightTorsionSample m F h M (2*Z)
  have hsub : S ⊆ V := by
    intro E hE
    obtain ⟨hh,ht⟩ := Finset.mem_filter.mp hE
    obtain ⟨hE',_⟩ := Finset.mem_filter.mp hh
    obtain ⟨_,hreg,hH⟩ := Finset.mem_filter.mp hE'
    exact Finset.mem_filter.mpr ⟨(heightSample_mem F h M hM (conductor_le_height hC) (by linarith) E).mpr hH.le,hreg,ht⟩
  change |(∑ E ∈ T, U X E*classExactOrderCount m E) -
      (∑ E ∈ T, if rationalTorsionException m E then 0 else U X E*classExactOrderCount m E)| ≤ _
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ E ∈ T, if rationalTorsionException m E then selmerSize F m E else 0 := by
      apply Finset.sum_le_sum
      intro E _
      let : Finite (SelmerClasses (shortCurve E.out) m) := hfin m (by omega) hm' E
      by_cases he : rationalTorsionException m E
      · rw [ite_eq_left he,ite_eq_left he,sub_zero,abs_mul,abs_of_nonneg (show 0 ≤ classExactOrderCount m E by unfold classExactOrderCount; positivity)]
        apply (mul_le_of_le_one_left (show 0 ≤ classExactOrderCount m E by unfold classExactOrderCount; positivity) (hU X E)).trans
        change (exactOrderCount (shortCurve E.out) m:ℝ) ≤ Nat.card (SelmerClasses (shortCurve E.out) m)
        exact_mod_cast exactOrderCount_le (shortCurve E.out) m
      · simp [he]
    _ = ∑ E ∈ S, selmerSize F m E := by
      change _ = ∑ E ∈ T.filter (rationalTorsionException m), selmerSize F m E
      exact (Finset.sum_filter ..).symm
    _ ≤ ∑ E ∈ V, selmerSize F m E := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ B*(2*Z)^(1/2+1/12:ℝ) := hb (2*Z) (by linarith)
    _ = _ := by rw [show (1/2+1/12:ℝ)=7/12 by norm_num,Real.mul_rpow (by norm_num) (by linarith),mul_assoc]

theorem ShellApprox.transfer {A B V : ℝ → ℝ → ℝ} {b C : ℝ}
    (hb : 0 < b) (hb' : b < 5/6) (hC : 0 ≤ C)
    (hAB : ∀ X Z : ℝ, 0 < X → 2 ≤ Z → |A X Z-B X Z| ≤ C*Z^b)
    (hBV : ShellApprox B V) : ShellApprox A V := by
  obtain ⟨d,D,hd,hd',hD,hBV⟩ := hBV
  refine ⟨max b d,C+D,hb.trans_le (le_max_left _ _),max_lt hb' hd',by positivity,?_⟩
  intro X Z hX hZ
  rw [show A X Z - V X Z = (A X Z - B X Z)+(B X Z-V X Z) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (hAB X Z hX hZ) (hBV X Z hX hZ)).trans ?_)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)) hC)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)) hD)

theorem shellApprox_restore_torsion (hC : LocalConductorInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (hG : GeometricMultiplicationInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (U : ℝ → IsoClass K → ℝ) (hU : ∀ X E, |U X E| ≤ 1)
    (V : ℝ → ℝ → ℝ)
    (ho : ShellApprox (torsionFreeOrbitShell ((actualConductorData hC).family negative) h m U) V) :
    ShellApprox (shellSum ((actualConductorData hC).family negative) h (fun X E => U X E*classExactOrderCount m E)) V := by
  obtain ⟨B,hB,hb⟩ := exactOrder_torsionFree_shell_error hC hR hI hG C hf negative h hm hm' U hU
  exact ShellApprox.transfer (by norm_num : (0:ℝ)<7/12) (by norm_num) hB hb ho

end SelmerRank
