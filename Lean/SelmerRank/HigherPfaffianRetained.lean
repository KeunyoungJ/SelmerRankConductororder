import SelmerRank.HigherOrbitLayer
import SelmerRank.HigherPfaffianArchPlace
import SelmerRank.HigherTransportRetained
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open NumberField WeierstrassCurve MulAction
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HigherLocalModels PfaffianWeilGroup QuarticPoint QuarticArchChart
attribute [local instance] PfaffianAdelicAction.action
variable {K : Type} [Field K] [NumberField K]
local notation "L" => AlgebraicClosure K

variable (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K))
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair)

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFive.finite
attribute [local instance 2000] archActionFive
open PfaffianAdelicAction CubicWeilUnfold HigherWeilLattice

def RetainedWithTransportFiveFor (Pred : (Fin 50 → K) → Prop) (b : ℝ) :=
  ∀ c X Z, 0 < X → 2 ≤ Z →
    let I := Retained hC 5 U c (T c) b X Z
    ∃ x : I → Fin 50 → K,
      (∀ i, ∃ t : GroupFive L, Transporter (actualTranslationFive (shortCurve i.1.val))
        (retainedCocycle 5 hC U c (T c) b X Z i) (x i) t) ∧
      (∀ i, invFive hD N₀ (x i) 0 = i.1.val.val.1 ∧ invFive hD N₀ (x i) 1 = i.1.val.val.2) ∧
      (∀ i v, solubleFive (WeilPairAdmissible.model (x i) v)) ∧
      (∀ i v, ∃ g : GroupFive (LocalField v), localVectorIntegral v (g • WeilPairAdmissible.model (x i) v)) ∧
      (∀ i, OrbitFive Pred (x i)) ∧
      (∀ i j, x i ∈ MulAction.orbit (GroupFive K) (x j) → i = j) ∧
      (∀ i, Nat.card (stabilizer (GroupFive K) (x i)) = 1) ∧
      ∀ i, let r := sectionAt (sectionsFive K) (archPairOf i.1.val)
        (5^Module.finrank ℚ K ≤ Nat.card (stabilizer (PfaffianWeilBeta.Arch K) r)) ∧
        ∃ g : PfaffianWeilBeta.Arch K, g • r = embed (x i)

include hInv in
theorem retained_ht_five (b : ℝ)
    (h : ∀ c X Z, 0 < X → 2 ≤ Z →
      ∀ i : Retained hC 5 U c (T c) b X Z,
        ∃ (x : Fin 50 → K) (t : GroupFive L),
          Transporter (actualTranslationFive (shortCurve i.1.val))
            (retainedCocycle 5 hC U c (T c) b X Z i) x t ∧
          (∀ v, solubleFive (WeilPairAdmissible.model x v)) ∧
          (∀ v, ∃ g : GroupFive (LocalField v), localVectorIntegral v (g • WeilPairAdmissible.model x v)) ∧
          let r := sectionAt (sectionsFive K) (archPairOf i.1.val)
          (5^Module.finrank ℚ K ≤ Nat.card (stabilizer (PfaffianWeilBeta.Arch K) r)) ∧
            ∃ g : PfaffianWeilBeta.Arch K, g • r = embed x) :
    RetainedWithTransportFiveFor hC U T hD N₀ TransportFive b := by
  intro c X Z hX hZ
  choose x t ht hsol hi ha using h c X Z hX hZ
  have hx i := pfaffian_rational_invariant hInv hD N₀ _ _ _ _ (ht i)
  have ho := retained_orbits_kept hC 5 U c (T c) b X Z
    (fun p => actualTranslationFive (shortCurve p.val)) (invFive hD N₀)
    (fun g y => invFive_act hInv hD N₀ g y) x hx (fun i => ⟨t i,ht i⟩)
  refine ⟨x,fun i => ⟨t i,ht i⟩,hx,hsol,hi,fun i g => ⟨i.1.val,retainedCocycle 5 hC U c (T c) b X Z i,?_,_,
    transporter_smul (actualTranslationFive _) (ht i) g⟩,ho.1,ho.2,ha⟩
  rw [retained_class]
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    have h := addOrderOf_nsmul_eq_zero (retainedClass 5 hC U c (T c) b X Z i)
    rw [retained_order] at h
    exact congrArg Subtype.val h
  · refine (retained_order 5 hC U c (T c) b X Z i).symm.dvd.trans ?_
    apply addOrderOf_dvd_of_nsmul_eq_zero
    exact Subtype.ext (addOrderOf_nsmul_eq_zero _)

include hInv in
theorem retained_transport_five (b : ℝ)
    (h : ∀ c X Z, 0 < X → 2 ≤ Z →
      ∀ i : Retained hC 5 U c (T c) b X Z,
        ∃ (x : Fin 50 → K) (t : GroupFive L),
          Transporter (actualTranslationFive (shortCurve i.1.val))
            (retainedCocycle 5 hC U c (T c) b X Z i) x t ∧
          (∀ v, solubleFive (WeilPairAdmissible.model x v)) ∧
          (∀ v, ∃ g : GroupFive (LocalField v), localVectorIntegral v (g • WeilPairAdmissible.model x v)) ∧
          let r := sectionAt (sectionsFive K) (archPairOf i.1.val)
          (5^Module.finrank ℚ K ≤ Nat.card (stabilizer (PfaffianWeilBeta.Arch K) r)) ∧
            ∃ g : PfaffianWeilBeta.Arch K, g • r = embed x) :
    RetainedModelsFiveFor hC U T hD N₀ TransportFive b := by
  intro c X Z hX hZ
  obtain ⟨x, _, rest⟩ := retained_ht_five hC U T hInv hD N₀ b h c X Z hX hZ
  exact ⟨x, rest⟩

end SelmerRank.HigherRecord
