import SelmerRank.ActualMultiplicationRankCells

/-! A dyadic estimate is enough. Aggregate over ideal classes
before applying the class multiplicity. In particular these inputs do not
require cumulative estimates at either endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank.ContentShell
variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)

def exactWeight (m : ℕ) (U : ℝ → IsoClass K → ℝ) (X : ℝ) (E : IsoClass K) : ℝ :=
  if rationalTorsionException m E then 0 else U X E * classExactOrderCount m E

def contentShell (m : ℕ) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (X Z : ℝ) : ℝ :=
  let A := fun t => ∑ p ∈ exactRawSample hC (chosenContent c) X t,
    exactWeight m U X (pairClass p)
  A (2*Z) - A Z

/-- The residue and archimedean factors in V already include the
reciprocal pair covolume. Neither 2/w nor the number of classes is in V. -/
def ContentEstimate (m : ℕ) (r : ℝ) (U : ℝ → IsoClass K → ℝ) (V : ℝ → ℝ → ℝ) : Prop :=
  ∀ c, ShellApprox (contentShell hC m U c) (fun X Z => r * (V X (2*Z) - V X Z))

theorem contentEstimate_transfer (negative : IsoClass K → Bool)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    {m : ℕ} {r : ℝ} {U : ℝ → IsoClass K → ℝ} {V : ℝ → ℝ → ℝ}
    (ho : ContentEstimate hC m r U V) :
    ShellApprox (torsionFreeOrbitShell ((actualConductorData hC).family negative) h m U)
      (fun X Z => r * pairShellVolume V K X Z) := by
  have aux (c : ClassGroup (𝓞 K)) := ho c
  unfold ShellApprox at aux
  choose b B hb hb' hB hcount using aux
  obtain ⟨c₀,_,hc⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  let w := (Units.torsionOrder K : ℝ)
  have hw : 0 < w := by
    dsimp [w,Units.torsionOrder]
    exact_mod_cast Nat.card_pos (α:=Units.torsion K)
  have hB₀ : 0 ≤ ∑ c, B c := Finset.sum_nonneg fun c _ => hB c
  refine ⟨b c₀, (2/w)*(∑ c, B c), hb c₀, hb' c₀, by positivity, ?_⟩
  intro X Z hX hZ
  let T := ∑ c, contentShell hC m U c X Z
  let D := V X (2*Z) - V X Z
  have hsum : 2*T = w * torsionFreeOrbitShell ((actualConductorData hC).family negative) h m U X Z := by
    have hs := exactRawShell_weighted hC negative h X Z (by linarith) (exactWeight m U X)
    rw [Subsingleton.elim (Fintype.ofFinite (ClassGroup (𝓞 K)))
      (inferInstance : Fintype (ClassGroup (𝓞 K)))] at hs
    exact hs
  have hmain : |T - (NumberField.classNumber K:ℝ)*(r*D)| ≤ (∑ c, B c)*Z^(b c₀) := by
    have hconst : (NumberField.classNumber K:ℝ)*(r*D) =
        ∑ _ : ClassGroup (𝓞 K), r*D := by simp [NumberField.classNumber]
    unfold T
    rw [hconst, ← Finset.sum_sub_distrib, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun c hmem => (hcount c X Z hX hZ).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (hc c hmem)) (hB c))
  have he : torsionFreeOrbitShell ((actualConductorData hC).family negative) h m U X Z =
      2*T/w := (eq_div_iff hw.ne').mpr (by linarith)
  rw [he]
  change |2*T/w - r*(2*(NumberField.classNumber K:ℝ)/w*D)| ≤ _
  rw [show 2*T/w - r*(2*(NumberField.classNumber K:ℝ)/w*D) =
    (2/w)*(T - (NumberField.classNumber K:ℝ)*(r*D)) by ring, abs_mul,
    abs_of_pos (div_pos (by norm_num) hw), mul_assoc]
  exact mul_le_mul_of_nonneg_left hmain (by positivity)

abbrev UnitEstimate (m : ℕ) (r : ℝ) :=
  ContentEstimate hC m r (fun _ _ => 1) (rawPairVolume hC)

variable (hBW : BarroeroWidmerInput) (hA : ClosedPointSupportBound K)
    (hP : PotentiallyMultiplicativeInput hC) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)

open Filter Asymptotics
open scoped Topology

def heightAverage (F : Family K) (h : FiniteCutoffs F) (m : ℕ) (Y : ℝ) : ℝ :=
  let M := (496:ℝ)^Module.finrank ℚ K
  heightSum F h M Y (selmerIncrement F m) / (heightSample F h M Y).card

def Calibration (F : Family K) (h : FiniteCutoffs F) (m : ℕ) (r : ℝ) : Prop :=
  r = (m:ℝ) ∨ ∃ Y : ℕ → ℝ, Tendsto Y atTop atTop ∧
    Tendsto (fun j => heightAverage F h m (Y j)) atTop (𝓝 (m:ℝ))

theorem calibration_of_height {F : Family K} {h : FiniteCutoffs F} {m : ℕ} (r : ℝ)
    (ht : HeightIncrementLimit F h m) : Calibration F h m r := by
  have hu : Tendsto (heightAverage F h m) atTop (𝓝 (m:ℝ)) := ht
  exact Or.inr ⟨fun j => (j:ℝ), tendsto_natCast_atTop_atTop, hu.comp tendsto_natCast_atTop_atTop⟩

include hBW hP hred hI hf in
theorem calibrated_of_unit (negative : IsoClass K → Bool) (hS : LocalConductorStability hC)
    {m : ℕ} {r : ℝ} (hm : 2 ≤ m) (hm' : m ≤ 5) (hu : TorsionFreeUnitOrbitEstimate hC negative
      (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative) m r)
    (ht : Calibration ((actualConductorData hC).family negative)
      (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative) m r) :
    r = (m:ℝ) ∧ HeightIncrementLimit ((actualConductorData hC).family negative)
      (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative) m := by
  let hV : OpenAITheoremAForFixedExtension K := fixedExtension_of_supportBound hA
  let h := actualFiniteCutoffs hV hC negative
  have hc := (hu.to_unit_actualMultiplication hC negative hred hI C hf h hm hm'
    ).to_common_actualMultiplication hC negative hBW hV hS hP hred hI C hf hm hm'
  have hr : Tendsto (heightAverage ((actualConductorData hC).family negative) h m) atTop (𝓝 r) :=
    actualHeight_limit hBW hV hC hS hP negative h m r
    (hc.saving hC negative h (fun _ _ => by norm_num))
    (height_axis_error_actualMultiplication hC hred hI C hf negative h hm hm' r)
  have he : r = (m:ℝ) := by
    rcases ht with e | ⟨Y,hY,hlim⟩
    · exact e
    · exact tendsto_nhds_unique (hr.comp hY) hlim
  rw [he] at hr
  exact ⟨he, hr⟩

include hBW hP hred hI hf in
theorem calibrated (negative : IsoClass K → Bool) (hS : LocalConductorStability hC)
    {m : ℕ} {r : ℝ} (hm : 2 ≤ m) (hm' : m ≤ 5) (ho : UnitEstimate hC m r)
    (ht : Calibration ((actualConductorData hC).family negative)
      (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative) m r) :
    r = (m:ℝ) ∧ HeightIncrementLimit ((actualConductorData hC).family negative)
      (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative) m :=
  calibrated_of_unit hC hBW hA hP hred hI C hf negative hS hm hm'
    (contentEstimate_transfer hC negative _ ho) ht

include hBW hP hred hI hf in
theorem mean (negative : IsoClass K → Bool) (hS : LocalConductorStability hC)
    (r : ℕ → ℝ) (ho : ∀ m, 2 ≤ m → m ≤ 5 → UnitEstimate hC m (r m))
    (ht : ∀ m, 2 ≤ m → m ≤ 5 → Calibration ((actualConductorData hC).family negative)
      (actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative) m (r m)) :
    MeanGoal ((actualConductorData hC).family negative) :=
  actualMeanGoal_of_torsionFree_orbits_actualMultiplication hC negative hBW hA hS hP hred hI C hf r
    (fun m hm hm' => contentEstimate_transfer hC negative _ (ho m hm hm'))
    (fun m hm hm' => (calibrated hC hBW hA hP hred hI C hf negative hS hm hm' (ho m hm hm') (ht m hm hm')).2)

variable {hC} (R : LocalRootNumberInput hC) (H : HilbertInput K)

abbrev CellEstimate (m : ℕ) (r : ℝ) :=
  ∀ Γ (i : CellIndex H Γ), ContentEstimate hC m r
    (fun X E => ind (actualCellInside R H Γ i X E)) (cellPairVolume R H Γ i)

end SelmerRank.ContentShell
