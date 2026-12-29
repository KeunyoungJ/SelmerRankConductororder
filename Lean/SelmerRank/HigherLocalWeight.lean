import SelmerRank.HigherLocalMass
import SelmerRank.HigherLocalContent
import SelmerRank.HigherRecordNorm

/-! A rational orbit with prescribed invariant pair and local
points receives exactly its global adelic weight. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherWeilNormalized HigherLocalModels HomogeneousDiscriminant WeilPairAdmissible
variable {K : Type} [Field K] [NumberField K]
local instance localChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

section Four
open QuadricWeilGroup
attribute [local instance] QuadricAdelicAction.action

theorem weight_four (c : IntegralContent K) (p : Pair K) (ha : p.val.1 ≠ 0) (hb : p.val.2 ≠ 0)
    (hc : contentIdeal p = (c.val : NFFractionalIdeal K)) (z : Fin 20 → K)
    (hp : invFour z 0 = p.val.1 ∧ invFour z 1 = p.val.2)
    (hs : ∀ v, solubleFour (model z v)) (a : AdelicVectors K 20)
    (h : ∀ v, ∃ g : GroupFour (LocalField v), g • model z v = (LocalIntegers v).subtype ∘ a v) :
    (∏ᶠ v, localFour v c (a v)) = QuadricAdelicAction.localWeight z := by
  apply global_four_mass c z a h
  · intro v
    obtain ⟨g,hg⟩ := h v
    have he := record_four p z hp v g (a v) hg.symm
    intro e
    rw [e,ZeroMemClass.coe_zero] at he
    exact (map_ne_zero _).mpr (mul_ne_zero (by norm_num) (shortCurve p).Δ'.ne_zero) he.symm
  · intro v
    obtain ⟨g,hg⟩ := h v
    have hi := invFour_act g (model z v)
    change invFour (g • model z v) = _ at hi
    rw [hg] at hi
    apply content_of_pair v _ _ p ha hb c hc 24 (by decide)
    · norm_num
      rw [←hp.1]
      refine (congrFun hi 0).trans ?_
      simp [invFour,model,Function.comp_def,←IntegralInvariantDiscriminant.evalA_map,map_ofNat]
    · norm_num
      rw [←hp.2]
      refine (congrFun hi 1).trans ?_
      simp [invFour,model,Function.comp_def,←IntegralInvariantDiscriminant.evalB_map,map_ofNat]
  · intro v
    obtain ⟨g,hg⟩ := h v
    rw [←hg]
    exact quadric_invariant g _ (hs v)

end Four
section Five
open PfaffianWeilGroup
attribute [local instance] PfaffianAdelicAction.action

theorem weight_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (c : IntegralContent K) (p : Pair K) (ha : p.val.1 ≠ 0) (hb : p.val.2 ≠ 0)
    (hc : contentIdeal p = (c.val : NFFractionalIdeal K)) (z : Fin 50 → K)
    (hp : invFive hD N₀ z 0 = p.val.1 ∧ invFive hD N₀ z 1 = p.val.2)
    (hs : ∀ v, solubleFive (model z v)) (a : AdelicVectors K 50)
    (h : ∀ v, ∃ g : GroupFive (LocalField v), g • model z v = (LocalIntegers v).subtype ∘ a v) :
    (∏ᶠ v, localFive v hD N₀ c (a v)) = PfaffianAdelicAction.localWeight z := by
  apply global_five_mass hD N₀ c z a h
  · intro v
    obtain ⟨g,hg⟩ := h v
    have he := record_five hInv hD N₀ p z hp v g (a v) hg.symm
    intro e
    rw [e,ZeroMemClass.coe_zero] at he
    exact (map_ne_zero _).mpr (mul_ne_zero (by norm_num) (shortCurve p).Δ'.ne_zero) he.symm
  · intro v
    obtain ⟨g,hg⟩ := h v
    have hi := invFive_act hInv hD N₀ g (model z v)
    change invFive hD N₀ (g • model z v) = _ at hi
    rw [hg] at hi
    apply content_of_pair v _ _ p ha hb c hc 6 (by decide)
    · norm_num
      rw [←hp.1]
      refine (congrFun hi 0).trans ?_
      simp [invFive,model,Function.comp_def,←IntegralInvariantDiscriminant.evalA_map,map_ofNat]
    · norm_num
      rw [←hp.2]
      refine (congrFun hi 1).trans ?_
      simp [invFive,model,Function.comp_def,←IntegralInvariantDiscriminant.evalB_map,map_ofNat]
  · intro v
    obtain ⟨g,hg⟩ := h v
    rw [←hg]
    exact pfaffian_invariant g _ (hs v)

end Five

end SelmerRank.HigherRecord
