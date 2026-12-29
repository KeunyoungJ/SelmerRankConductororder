import SelmerRank.HigherRecordLocal
import SelmerRank.HigherWeilMultiplicity
import SelmerRank.QuadricAdelicMass
import SelmerRank.PfaffianAdelicMass

/-! Agreement of the reciprocal local mass with the finite-place
record weight at an integral representative. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open WeilPairAction WeilPairCoset HigherWeilMultiplicity HigherLocalModels WeilPairAdmissible HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local instance localCharZero : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem integral_cosets {N G : Type} [Group N] [Group G] {m n k d : ℕ}
    (C : Chart (LocalField v) N G m n k d) (U : Subgroup G)
    (x : Fin d → LocalField v) (g : G) (a : Fin d → LocalIntegers v)
    (he : C.act g x = (LocalIntegers v).subtype ∘ a) :
    letI := C.action
    Nat.card (AdmissibleCoset U x id (localVectorIntegral v)) =
      Nat.card (arrivals v C U ((LocalIntegers v).subtype ∘ a) (localVectorIntegral v)) := by
  let := C.action
  rw [←he,←Nat.card_congr (WeilPairAdmissible.arrival v C U _ _)]
  exact Nat.card_congr (AdmissibleCoset.translateEquiv U g x (localVectorIntegral v)).symm

section Four
open QuadricWeilLocal QuadricWeilGroup
attribute [local instance] QuadricAdelicAction.action

theorem local_four_mass (c : IntegralContent K) (z : Fin 20 → K) (a : Fin 20 → LocalIntegers v)
    (g : GroupFour (LocalField v)) (he : g • model z v = (LocalIntegers v).subtype ∘ a)
    (hd : quadricDeltaStarData.eval a ≠ 0)
    (hc : content quadricDeltaStarInvariantPair v (localNatOrder v 24 + (contentAt c v).toNat) a)
    (hs : solubleFour ((LocalIntegers v).subtype ∘ a)) :
    localFour v c a = (1:ℝ) / Nat.card (QuadricAdelicAction.Local v (model z v)) := by
  rw [localFour,placeWeight,ite_eq_left ⟨hd,hc,hs⟩]
  have h := integral_cosets v (four (LocalField v)) (groupU v) (model z v) g a he
  exact congrArg (fun n : ℕ => (1:ℝ)/n) ((Nat.card_congr (allFourEquiv v a)).symm.trans h.symm)

end Four

section Five
open PfaffianWeilLocal PfaffianWeilGroup
attribute [local instance] PfaffianAdelicAction.action

theorem local_five_mass (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (c : IntegralContent K) (z : Fin 50 → K) (a : Fin 50 → LocalIntegers v)
    (g : GroupFive (LocalField v)) (he : g • model z v = (LocalIntegers v).subtype ∘ a)
    (hd : (pfaffianScaledDiscriminantData hD).eval a ≠ 0)
    (hc : content (pfaffianActualInvariantPair hD N₀) v (localNatOrder v 6 + (contentAt c v).toNat) a)
    (hs : solubleFive ((LocalIntegers v).subtype ∘ a)) :
    localFive v hD N₀ c a = (1:ℝ) / Nat.card (PfaffianAdelicAction.Local v (model z v)) := by
  rw [localFive,placeWeight,ite_eq_left ⟨hd,hc,hs⟩]
  have h := integral_cosets v (five (LocalField v)) (groupU v) (model z v) g a he
  exact congrArg (fun n : ℕ => (1:ℝ)/n) ((Nat.card_congr (allFiveEquiv v a)).symm.trans h.symm)

end Five

theorem mass_cosets {N G : Type} [Group N] [Group G] {m n k d : ℕ}
    (C : Chart (LocalField v) N G m n k d) (U : Subgroup G)
    (x : Fin d → LocalField v) (g : G) (a : Fin d → LocalIntegers v)
    (he : C.act g x = (LocalIntegers v).subtype ∘ a)
    (hf : Finite (arrivals v C U ((LocalIntegers v).subtype ∘ a) (localVectorIntegral v))) :
    letI := C.action
    M v C U x ≠ 0 ∧ M v C U x ≠ ⊤ ∧
      M v C U x = (Nat.card (AdmissibleCoset U x id (localVectorIntegral v)) : ℝ≥0∞) := by
  let := C.action
  rw [←invariant v C U g x,he]
  have hi : localVectorIntegral v ((LocalIntegers v).subtype ∘ a) := fun i => (a i).property
  have h := active v C U _ hf ⟨1,by rw [C.act_one]; exact hi⟩
  exact ⟨h.1,h.2,by rw [finite v C U _ hf,integral_cosets v C U x g a he]⟩

section Four
open QuadricWeilLocal QuadricWeilGroup
attribute [local instance] QuadricAdelicAction.action

theorem global_four_mass (c : IntegralContent K) (z : Fin 20 → K) (a : AdelicVectors K 20)
    (h : ∀ v, ∃ g : GroupFour (LocalField v), g • model z v = (LocalIntegers v).subtype ∘ a v)
    (hd : ∀ v, quadricDeltaStarData.eval (a v) ≠ 0)
    (hc : ∀ v, content quadricDeltaStarInvariantPair v (localNatOrder v 24 + (contentAt c v).toNat) (a v))
    (hs : ∀ v, solubleFour ((LocalIntegers v).subtype ∘ a v)) :
    (∏ᶠ v, localFour v c (a v)) = QuadricAdelicAction.localWeight z := by
  unfold QuadricAdelicAction.localWeight
  apply congrArg (fun f : FinitePrime K → ℝ => ∏ᶠ v, f v)
  funext v
  obtain ⟨g,hg⟩ := h v
  exact local_four_mass v c z (a v) g hg (hd v) (hc v) (hs v)

end Four

section Five
open PfaffianWeilLocal PfaffianWeilGroup
attribute [local instance] PfaffianAdelicAction.action

theorem global_five_mass (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (c : IntegralContent K) (z : Fin 50 → K) (a : AdelicVectors K 50)
    (h : ∀ v, ∃ g : GroupFive (LocalField v), g • model z v = (LocalIntegers v).subtype ∘ a v)
    (hd : ∀ v, (pfaffianScaledDiscriminantData hD).eval (a v) ≠ 0)
    (hc : ∀ v, content (pfaffianActualInvariantPair hD N₀) v
      (localNatOrder v 6 + (contentAt c v).toNat) (a v))
    (hs : ∀ v, solubleFive ((LocalIntegers v).subtype ∘ a v)) :
    (∏ᶠ v, localFive v hD N₀ c (a v)) = PfaffianAdelicAction.localWeight z := by
  unfold PfaffianAdelicAction.localWeight
  apply congrArg (fun f : FinitePrime K → ℝ => ∏ᶠ v, f v)
  funext v
  obtain ⟨g,hg⟩ := h v
  exact local_five_mass v hD N₀ c z (a v) g hg (hd v) (hc v) (hs v)

end Five

end SelmerRank.HigherRecord
