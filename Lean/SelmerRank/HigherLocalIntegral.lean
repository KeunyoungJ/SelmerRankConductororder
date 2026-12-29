import SelmerRank.HigherLocalModels

/-! The discriminant of the model and that of the normalized short
equation differ by a fixed multiplier. The full matrix change is
corrected to determinant character one at the original integral pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField Matrix WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherLocalIntegral
open HigherWeilNormalized HigherWeilCorrection HigherLocalModels WeilPairAction

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective

theorem curve_disc (z : Fin 2 → F) : (quarticLocalShortCurve v z).Δ =
    -16 * (4 * z 0 ^ 3 + 27 * z 1 ^ 2) := by
  rw [Δ_of_isShortNF]
  rfl

theorem disc_four (x : Fin 20 → F) :
    quadricDiscriminant x = (2^32*27:F) * (quarticLocalShortCurve v (invFour x)).Δ := by
  have he := quadricDeltaStarInvariantPair.eval_formula x
  rw [quadricDeltaStarData_eval] at he
  rw [curve_disc]
  change _ = (2^32*27:F) * (-16 * (4 * (quadricDeltaStarInvariantPair.evalA x / 331776)^3 +
    27 * (quadricDeltaStarInvariantPair.evalB x / 191102976)^2))
  linear_combination (1/314928:F) * he

theorem disc_five (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (x : Fin 50 → F) :
    pfaffianDiscriminant x = (32:F) * (quarticLocalShortCurve v (invFive hD N₀ x)).Δ := by
  have he := (pfaffianActualInvariantPair hD N₀).eval_formula x
  rw [pfaffianScaledDiscriminantData_eval] at he
  rw [curve_disc]
  change _ = (32:F) * (-16 * (4 * ((pfaffianActualInvariantPair hD N₀).evalA x / 1296)^3 +
    27 * ((pfaffianActualInvariantPair hD N₀).evalB x / 46656)^2))
  linear_combination (1/68024448:F) * he

def SameDisc {N G : Type} [Group N] [Group G] {m n k d : ℕ}
    (C : Chart F N G m n k d) (p : (Fin d → F) → Fin 2 → F) (x : Fin d → F) : Prop :=
  ∃ g : Mat m F, ∃ h : Mat n F, g.det ≠ 0 ∧ h.det ≠ 0 ∧
    localVectorIntegral v (C.transform x g h) ∧
    (quarticLocalShortCurve v (p (C.transform x g h))).Δ = (quarticLocalShortCurve v (p x)).Δ

theorem change_of_disc {N G : Type} [Group N] [Group G] {m n k d : ℕ}
    (C : Chart F N G m n k d) (p : (Fin d → F) → Fin 2 → F)
    (Δ : (Fin d → F) → F) (a : F)
    (h : ∀ y, Δ y = a * (quarticLocalShortCurve v (p y)).Δ)
    (x : Fin d → F) (hx : SameDisc v C p x) : IntegralChange v C Δ x := by
  obtain ⟨g,b,hg,hb,hi,he⟩ := hx
  exact ⟨g,b,hg,hb,hi,by rw [h,h,he]⟩

theorem change_four (x : Fin 20 → F) (hx : SameDisc v (four F) invFour x) :
    IntegralChange v (four F) quadricDiscriminant x :=
  change_of_disc v _ _ _ _ (disc_four v) x hx

theorem change_five (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (x : Fin 50 → F) (hx : SameDisc v (five F) (invFive hD N₀) x) :
    IntegralChange v (five F) pfaffianDiscriminant x :=
  change_of_disc v _ _ _ _ (disc_five v hD N₀) x hx

theorem integral_base (c : ℕ) (z : Fin 2 → F) (hz : z ∈ quarticLocalInvariantBase v c) :
    regular z ∧ localVectorIntegral v z := by
  refine ⟨hz.2,fun i => ?_⟩
  have h := hz.1.1
  have ht (n : ℕ) : residueThreshold n ≤ 1 := by
    simp [residueThreshold]
  fin_cases i
  · exact h.1.trans (ht _)
  · exact h.2.trans (ht _)

end SelmerRank.HigherLocalIntegral
