import SelmerRank.ActualMultiplicationRankCells
import SelmerRank.ActualShaCorankFactors
import SelmerRank.ActualCorankMultiplication
import SelmerRank.KramerExtensionParity

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField Topology

namespace SelmerRank

section PrimaryRank
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)
    (hMW : MordellWeilInput K)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hR hP hred hI hf hGood hKT hMW in
/-- The previously separate pointwise rank and Selmer size hypotheses
follow from geometric divisibility, Mordell-Weil and the primary decomposition.
The decomposition and the parity hypotheses must describe the actual coranks. -/
theorem actualRankWithoutShaGoal_of_primary_actualMultiplication (hs : IncrementComparison F₀ h₀ 5 (fun _ _ => 1))
    (hs₄ : IncrementComparison F₀ h₀ 4 (fun _ _ => 1))
    (hc₄ : CellComparison R H h₀ 4)
    (hc₅ : NumberField.IsTotallyReal K → CellComparison R H h₀ 5)
    (m₂ m₅ : IsoClass K → ℕ)
    (h₂ : @PrimaryCorankInput K _ _ 2 ⟨by decide⟩ m₂)
    (h₅ : NumberField.IsTotallyReal K → @PrimaryCorankInput K _ _ 5 ⟨by decide⟩ m₅)
    (hp₂ : ∀ Γ : FiniteTwistGroup K, RelativeParity F₀ (twistPartition Γ.val) m₂)
    (hp₅ : NumberField.IsTotallyReal K → ∀ E, rootNegative R E = decide (m₅ E % 2 = 1)) :
    RankWithoutShaGoal F₀ := by
  apply actualRankWithoutShaGoal_of_shells_actualMultiplication R H hBW hA hR hP hred hI C hf hGood hKT hMW
    hs hs₄ hc₄ hc₅ m₂ m₅
  · exact @primary_corank_rank K _ _ 2 ⟨by decide⟩ m₂ h₂
  · exact primary_corank_two_factors_actualMultiplication hMW (actualConductorData hC).candidateNorm (rootNegative R) m₂ h₂
  · exact hp₂
  · intro hreal
    exact @primary_corank_rank K _ _ 5 ⟨by decide⟩ m₅ (h₅ hreal)
  · intro hreal
    exact primary_corank_five_bound_actualMultiplication hMW (actualConductorData hC).candidateNorm (rootNegative R) m₅ (h₅ hreal)
  · exact hp₅
end PrimaryRank

section CommonShellRank
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
variable (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)
    (hMW : MordellWeilInput K)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hR hP hred hI hf hGood hKT hMW in
/-- S uses the common shell estimates at levels four and five,
the qualitative height calibration, actual finite-level Kummer
factors, Kramer relative parity and the totally-real 5-parity theorem.
The comparisons with the actual infinite Selmer corank remain explicit. -/
theorem actualRankWithoutShaGoal_of_common_shells_actualMultiplication
    (r₄ r₅ : ℝ)
    (hs₄ : CommonShellCount F₀ h₀ 4 r₄ (fun _ _ => 1))
    (hs₅ : CommonShellCount F₀ h₀ 5 r₅ (fun _ _ => 1))
    (ht₄ : HeightIncrementLimit F₀ h₀ 4)
    (ht₅ : HeightIncrementLimit F₀ h₀ 5)
    (hc₄ : ∀ Γ (i : CellIndex H Γ), CommonShellCount F₀ h₀ 4 r₄
      (fun X E => ind (actualCellInside R H Γ i X E)))
    (hc₅ : NumberField.IsTotallyReal K → ∀ Γ (i : CellIndex H Γ), CommonShellCount F₀ h₀ 5 r₅
      (fun X E => ind (actualCellInside R H Γ i X E)))
    (m₂ m₅ : IsoClass K → ℕ)
    (h₂ : @PrimaryCorankInput K _ _ 2 ⟨by decide⟩ m₂)
    (h₅ : NumberField.IsTotallyReal K → @PrimaryCorankInput K _ _ 5 ⟨by decide⟩ m₅)
    (hKTall : KramerTunnellParityInput R)
    (hK : KramerCorankComparison m₂)
    (hGM : TotallyRealCorankParityInput R m₅) :
    RankWithoutShaGoal F₀ := by
  let hS := localRootStability_conductor R hR
  have e₄ := hs₄.calibrate_actualMultiplication hBW hA hC hS hP hred hI C hf (rootNegative R) (by decide) (by decide) ht₄
  have e₅ := hs₅.calibrate_actualMultiplication hBW hA hC hS hP hred hI C hf (rootNegative R) (by decide) (by decide) ht₅
  have hcell₄ := cellComparison_of_common_shells hC R H h₀ e₄ hc₄
  have hcell₅ := fun hreal => cellComparison_of_common_shells hC R H h₀ e₅ (hc₅ hreal)
  rw [e₄] at hs₄
  rw [e₅] at hs₅
  exact actualRankWithoutShaGoal_of_primary_actualMultiplication R H hBW hA hR hP hred hI C hf hGood hKT hMW
    (hs₅.saving hC (rootNegative R) h₀ (fun _ _ => by norm_num))
    (hs₄.saving hC (rootNegative R) h₀ (fun _ _ => by norm_num))
    hcell₄ hcell₅ m₂ m₅ h₂ h₅
    (relativeParity_of_norm_formula R H hKTall m₂ hK)
    (fun hreal E => absParity_of_rootSign _ _ (hGM hreal E))
end CommonShellRank

section UnitRank
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}

variable (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hR hP hred hI hf hGood hKT in
theorem actualRankWithoutShaGoal_of_unit_orbits_actualMultiplication
    (r₄ r₅ : ℝ)
    (ho₄ : UnitOrbitEstimate hC (rootNegative R) h₀ 4 r₄)
    (ho₅ : UnitOrbitEstimate hC (rootNegative R) h₀ 5 r₅)
    (ht₄ : HeightIncrementLimit F₀ h₀ 4)
    (ht₅ : HeightIncrementLimit F₀ h₀ 5)
    (hc₄ : ∀ Γ (i : CellIndex H Γ), CommonShellCount F₀ h₀ 4 r₄
      (fun X E => ind (actualCellInside R H Γ i X E)))
    (hc₅ : NumberField.IsTotallyReal K → ∀ Γ (i : CellIndex H Γ), CommonShellCount F₀ h₀ 5 r₅
      (fun X E => ind (actualCellInside R H Γ i X E)))
    (m₂ m₅ : IsoClass K → ℕ)
    (h₂ : @PrimaryCorankInput K _ _ 2 ⟨by decide⟩ m₂)
    (h₅ : NumberField.IsTotallyReal K → @PrimaryCorankInput K _ _ 5 ⟨by decide⟩ m₅)
    (hKTall : KramerTunnellParityInput R)
    (hK : KramerCorankComparison m₂)
    (hGM : TotallyRealCorankParityInput R m₅) :
    RankWithoutShaGoal F₀ := by
  have hMW := actualMordellWeil_withoutGeometricInput hC hred hI C hf
  have hS := localRootStability_conductor R hR
  have hs₄ := ho₄.to_common_actualMultiplication hC (rootNegative R) hBW hA hS hP hred hI C hf (by decide) (by decide)
  have hs₅ := ho₅.to_common_actualMultiplication hC (rootNegative R) hBW hA hS hP hred hI C hf (by decide) (by decide)
  exact actualRankWithoutShaGoal_of_common_shells_actualMultiplication R H hBW hA hR hP hred hI C hf hGood hKT hMW
    r₄ r₅ hs₄ hs₅ ht₄ ht₅ hc₄ hc₅ m₂ m₅ h₂ h₅ hKTall hK hGM
end UnitRank

section CellRank
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}

variable (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hR hP hred hI hf hGood hKT in
theorem actualRankWithoutShaGoal_of_cell_orbits_actualMultiplication
    (r₄ r₅ : ℝ)
    (ho₄ : UnitOrbitEstimate hC (rootNegative R) h₀ 4 r₄)
    (ho₅ : UnitOrbitEstimate hC (rootNegative R) h₀ 5 r₅)
    (ht₄ : HeightIncrementLimit F₀ h₀ 4)
    (ht₅ : HeightIncrementLimit F₀ h₀ 5)
    (hc₄ : ∀ Γ (i : CellIndex H Γ), CellOrbitEstimate R H Γ i h₀ 4 r₄)
    (hc₅ : NumberField.IsTotallyReal K → ∀ Γ (i : CellIndex H Γ), CellOrbitEstimate R H Γ i h₀ 5 r₅)
    (m₂ m₅ : IsoClass K → ℕ)
    (h₂ : @PrimaryCorankInput K _ _ 2 ⟨by decide⟩ m₂)
    (h₅ : NumberField.IsTotallyReal K → @PrimaryCorankInput K _ _ 5 ⟨by decide⟩ m₅)
    (hKTall : KramerTunnellParityInput R)
    (hK : KramerCorankComparison m₂)
    (hGM : TotallyRealCorankParityInput R m₅) :
    RankWithoutShaGoal F₀ := by
  exact actualRankWithoutShaGoal_of_unit_orbits_actualMultiplication R H hBW hA hR hP hred hI C hf hGood hKT
    r₄ r₅ ho₄ ho₅ ht₄ ht₅
    (fun Γ i => (hc₄ Γ i).to_common_actualMultiplication R H Γ i hBW hA hR hred hI C hf h₀ (by decide) (by decide))
    (fun htr Γ i => (hc₅ htr Γ i).to_common_actualMultiplication R H Γ i hBW hA hR hred hI C hf h₀ (by decide) (by decide))
    m₂ m₅ h₂ h₅ hKTall hK hGM
end CellRank

section ActualCorank
variable {K : Type} [Field K] [NumberField K]
variable {hC : LocalConductorInput K}
variable (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hR hP hred hI hf hGood hKT in
theorem actualRankWithoutShaGoal_of_actual_corank_actualMultiplication
    (r₄ r₅ : ℝ)
    (ho₄ : UnitOrbitEstimate hC (rootNegative R) h₀ 4 r₄)
    (ho₅ : UnitOrbitEstimate hC (rootNegative R) h₀ 5 r₅)
    (ht₄ : HeightIncrementLimit F₀ h₀ 4)
    (ht₅ : HeightIncrementLimit F₀ h₀ 5)
    (hc₄ : ∀ Γ (i : CellIndex H Γ), CellOrbitEstimate R H Γ i h₀ 4 r₄)
    (hc₅ : NumberField.IsTotallyReal K → ∀ Γ (i : CellIndex H Γ), CellOrbitEstimate R H Γ i h₀ 5 r₅)
    (hKTall : KramerTunnellParityInput R)
    (hK : KramerCorankComparison (actualTwoCorank (K:=K)))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal F₀ := by
  have h₂ := @actualPrimaryCorankInput_withoutGeometricInput K _ _ hC hred hI C hf 2 ⟨by decide⟩ (by decide)
  have h₅ := @actualPrimaryCorankInput_withoutGeometricInput K _ _ hC hred hI C hf 5 ⟨by decide⟩ (by decide)
  exact actualRankWithoutShaGoal_of_cell_orbits_actualMultiplication R H hBW hA hR hP hred hI C hf hGood hKT
    r₄ r₅ ho₄ ho₅ ht₄ ht₅ hc₄ hc₅ actualTwoCorank actualFiveCorank h₂ (fun _ => h₅) hKTall hK hGM
end ActualCorank

section NonsquareParity
variable {K : Type} [Field K] [NumberField K]
variable {hC : LocalConductorInput K}
variable (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs hA hC (rootNegative R)

include hBW hR hP hred hI hf hGood hKT in
theorem actualRankWithoutShaGoal_of_nonsquare_parity_actualMultiplication
    (r₄ r₅ : ℝ)
    (ho₄ : UnitOrbitEstimate hC (rootNegative R) h₀ 4 r₄)
    (ho₅ : UnitOrbitEstimate hC (rootNegative R) h₀ 5 r₅)
    (ht₄ : HeightIncrementLimit F₀ h₀ 4)
    (ht₅ : HeightIncrementLimit F₀ h₀ 5)
    (hc₄ : ∀ Γ (i : CellIndex H Γ), CellOrbitEstimate R H Γ i h₀ 4 r₄)
    (hc₅ : NumberField.IsTotallyReal K → ∀ Γ (i : CellIndex H Γ), CellOrbitEstimate R H Γ i h₀ 5 r₅)
    (hKTall : KramerTunnellNonsquare R)
    (hK : KramerCorankNonsquare (actualTwoCorank (K:=K)))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal F₀ :=
  actualRankWithoutShaGoal_of_actual_corank_actualMultiplication R H hBW hA hR hP hred hI C hf hGood hKT
    r₄ r₅ ho₄ ho₅ ht₄ ht₅ hc₄ hc₅ (KramerTunnellNonsquare.to_all R hKTall)
    (KramerCorankNonsquare.to_all _ hK) hGM
end NonsquareParity

section TorsionFreeRank
variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : ClosedPointSupportBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC (rootNegative R)

include hBW hR hP hred hI hf hGood hKT in
theorem actualRankWithoutShaGoal_of_torsionFree_orbits_actualMultiplication
    (r₄ r₅ : ℝ)
    (ho₄ : TorsionFreeUnitOrbitEstimate hC (rootNegative R) h₀ 4 r₄)
    (ho₅ : TorsionFreeUnitOrbitEstimate hC (rootNegative R) h₀ 5 r₅)
    (ht₄ : HeightIncrementLimit F₀ h₀ 4)
    (ht₅ : HeightIncrementLimit F₀ h₀ 5)
    (hc₄ : ∀ Γ (i : CellIndex H Γ), TorsionFreeCellOrbitEstimate R H Γ i h₀ 4 r₄)
    (hc₅ : NumberField.IsTotallyReal K → ∀ Γ (i : CellIndex H Γ), TorsionFreeCellOrbitEstimate R H Γ i h₀ 5 r₅)
    (hKTall : KramerTunnellNonsquare R)
    (hK : KramerCorankNonsquare (actualTwoCorank (K:=K)))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal F₀ :=
  actualRankWithoutShaGoal_of_nonsquare_parity_actualMultiplication R H hBW (fixedExtension_of_supportBound hA)
    hR hP hred hI C hf hGood hKT r₄ r₅
    (ho₄.to_unit_actualMultiplication hC (rootNegative R) hred hI C hf h₀ (by decide) (by decide))
    (ho₅.to_unit_actualMultiplication hC (rootNegative R) hred hI C hf h₀ (by decide) (by decide))
    ht₄ ht₅
    (fun Γ i => (hc₄ Γ i).to_cell_actualMultiplication hred hI C hf R H Γ i h₀ (by decide) (by decide))
    (fun hreal Γ i => (hc₅ hreal Γ i).to_cell_actualMultiplication hred hI C hf R H Γ i h₀ (by decide) (by decide))
    hKTall hK hGM
end TorsionFreeRank

section ExtensionParity
variable {K : Type} [Field K] [NumberField K]
theorem actualKramerCorankNonsquare_of_extension_actualMultiplication (hC : LocalConductorInput K)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hK : KramerExtensionCorankParityInput (K:=K)) :
    KramerCorankNonsquare (actualTwoCorank (K:=K)) := by
  intro E d hd
  have h : ∀ x : K, x^2 ≠ (d:K) := by
    intro x hx
    have hx₀ : x ≠ 0 := by intro hz; rw [hz,zero_pow (by decide)] at hx; exact d.ne_zero hx.symm
    apply hd (Units.mk0 x hx₀)
    apply Units.ext
    exact hx.symm
  let : NumberField (QuadraticField d h) := quadraticNumberField d h
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hpar := hK E d h
  have hadd := quadraticCorank_addition_withoutGeometricInput d h E.out 2 hC hred hI C hf (by decide)
  have he : pairClass E.out = E := Quotient.out_eq E
  change (actualSelmerCorank 2 (pairClass (baseChangePair (L:=QuadraticField d h) E.out)):ZMod 2) = _ at hpar
  have ht : pairClass (twistPair d E.out) = twist (squareClass d) (pairClass E.out) :=
    (twist_pair_mk d E.out).symm
  rw [hadd,ht,he,add_comm] at hpar
  exact hpar

variable {hC : LocalConductorInput K}
variable (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : ClosedPointSupportBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC (rootNegative R)

include hBW hR hP hred hI hf hGood hKT in
theorem actualRankWithoutShaGoal_of_extension_parity_actualMultiplication
    (r₄ r₅ : ℝ)
    (ho₄ : TorsionFreeUnitOrbitEstimate hC (rootNegative R) h₀ 4 r₄)
    (ho₅ : TorsionFreeUnitOrbitEstimate hC (rootNegative R) h₀ 5 r₅)
    (ht₄ : HeightIncrementLimit F₀ h₀ 4)
    (ht₅ : HeightIncrementLimit F₀ h₀ 5)
    (hc₄ : ∀ Γ (i : CellIndex H Γ), TorsionFreeCellOrbitEstimate R H Γ i h₀ 4 r₄)
    (hc₅ : NumberField.IsTotallyReal K → ∀ Γ (i : CellIndex H Γ), TorsionFreeCellOrbitEstimate R H Γ i h₀ 5 r₅)
    (hKTall : KramerTunnellNonsquare R)
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) : RankWithoutShaGoal F₀ :=
  actualRankWithoutShaGoal_of_torsionFree_orbits_actualMultiplication R H hBW hA hR hP hred hI C hf hGood hKT
    r₄ r₅ ho₄ ho₅ ht₄ ht₅ hc₄ hc₅ hKTall (actualKramerCorankNonsquare_of_extension_actualMultiplication hC hred hI C hf hK) hGM
end ExtensionParity

end SelmerRank
