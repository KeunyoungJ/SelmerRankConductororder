import SelmerRank.CenteredShell

/-! Restore torsion and the factor from integral representatives
in the signed comparison on the strict dyadic shell. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (negative : IsoClass K → Bool)
local notation "F" => WildExponents.family (actualConductorData hC) negative
variable (h : FiniteCutoffs ((actualConductorData hC).family negative)) (m : ℕ) (U : ℝ → IsoClass K → ℝ)

include hred hI hf in
theorem signed_increment (hm : 2 ≤ m) (hm' : m ≤ 5) (hU : ∀ X E, |U X E| ≤ 1)
    (hs : Centered.Comparison hC m m U) :
    IncrementComparison F h m U := by
  have ho := Centered.comparison_all hC negative h hU (m:=m) (r:=(m:ℝ)) hs
  obtain ⟨b,B,hb,hb',hB,h₁⟩ := shellApprox_restore_torsion_actualMultiplication hC hred hI C hf negative h
    hm hm' U hU _ ho
  have he : ExactOrbitShellCount F h m m U :=
    ⟨b,0,B,shellSum F h U,hb,hb',le_rfl,hB,fun _ _ _ _ => by simp,h₁⟩
  exact (ExactOrbitShellCount.to_increment_actualMultiplication hC hred hI C hf negative h hm hm' U hU he).saving
    hC negative h hU

end SelmerRank.HigherRecord
