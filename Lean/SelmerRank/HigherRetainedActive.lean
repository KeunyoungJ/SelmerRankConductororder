import SelmerRank.HigherBetaWindow
import SelmerRank.HigherActiveProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice HomogeneousDiscriminant CubicWeilFinite WeilPairAdmissible
open HigherLocalModels HigherWeilNormalized
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K] {d : ℕ}
    (t : Data d K)


variable {n e : ℕ}

theorem active_finprod (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K))
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (x : AdelicVectors K (n+1)) (hx : RegularVector D x)
    (h : ∀ v, v ∉ S → D.eval (x v) ≠ 0 → localNatOrder v (D.eval (x v)) ≤ 1 → w v (x v) = 1) :
    localProduct S w x (D.activePrimes S x) = ∏ᶠ v, w v (x v) := by
  rw [localProduct]
  symm
  apply finprod_eq_finsetProd_of_mulSupport_subset
  intro v hv
  by_contra ht
  apply hv
  refine h v (fun e => ht (Finset.mem_union_left _ e)) (hx.1 v) ?_
  by_contra! hp
  have hd : x v ∈ D.deepRegion v 2 := (localResidueIdeal_iff v _ _).mpr (Or.inr hp)
  exact ht (Finset.mem_union_right _ ((D.activePrimes_mem S x hx.2 v).mpr
    ⟨hd,fun e => ht (Finset.mem_union_left _ e)⟩))

variable (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b X Z : ℝ)
    (hS : wildPlaces K ⊆ S) (hcontent : contentSupport (chosenContent c) ⊆ S)

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
variable (q : Class K) (t : Data 20 K)
    (h : ∀ v (x : Fin 20 → LocalField v), beta q v • x = twist t v x)

include hS hcontent h in
theorem retained_active_four (hL : LowFour K) (i : Retained hC 4 U c S b X Z)
    (x : Fin 20 → K) (hp : invFour x 0 = i.1.val.val.1 ∧ invFour x 1 = i.1.val.val.2)
    (hs : ∀ v, solubleFour (model x v)) (z : GlobalTwistedVectors (twist t))
    (hz : z.val ∈ MulAction.orbit (GroupFour K) x) :
    localProduct S (fun v => localFour v (chosenContent c)) (globalRecord t z)
      (quadricDeltaStarData.activePrimes S (globalRecord t z)) = localWeight x := by
  obtain ⟨g,hg⟩ := hz
  have hp' : invFour z.val 0 = i.1.val.val.1 ∧ invFour z.val 1 = i.1.val.val.2 := by
    rw [←hg,show invFour (g • x) = _ from invFour_act g x]
    exact hp
  rw [active_finprod _ _ _ _ (regular_record_four q t h z i.1.val hp')
    (fun v hv => HigherRecord.good_four v hL _ S hS hcontent hv _)]
  obtain ⟨ha,hb,hc⟩ := retained_data hC 4 U c S b X Z i
  refine weight_four _ _ ha hb hc x hp hs _ (fun v => ⟨beta q v * phi K g v,?_⟩)
  rw [mul_smul,global_cast,←h,←hg]
  exact congrArg ((beta q v) • ·) (congrFun (model_smul g x).symm v)

end Four

section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
variable (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (q : Class K) (t : Data 50 K)
    (h : ∀ v (x : Fin 50 → LocalField v), beta q v • x = twist t v x)

include hInv hS hcontent h in
theorem retained_active_five (hL : LowFive K) (i : Retained hC 5 U c S b X Z)
    (x : Fin 50 → K) (hp : invFive hD N₀ x 0 = i.1.val.val.1 ∧ invFive hD N₀ x 1 = i.1.val.val.2)
    (hs : ∀ v, solubleFive (model x v)) (z : GlobalTwistedVectors (twist t))
    (hz : z.val ∈ MulAction.orbit (GroupFive K) x) :
    localProduct S (fun v => localFive v hD N₀ (chosenContent c)) (globalRecord t z)
      ((pfaffianScaledDiscriminantData hD).activePrimes S (globalRecord t z)) = localWeight x := by
  obtain ⟨g,hg⟩ := hz
  have hp' : invFive hD N₀ z.val 0 = i.1.val.val.1 ∧ invFive hD N₀ z.val 1 = i.1.val.val.2 := by
    rw [←hg,show invFive hD N₀ (g • x) = _ from invFive_act hInv hD N₀ g x]
    exact hp
  rw [active_finprod _ _ _ _ (regular_record_five hInv hD N₀ q t h z i.1.val hp')
    (fun v hv => HigherRecord.good_five v hInv hD N₀ hL _ S hS hcontent hv _)]
  obtain ⟨ha,hb,hc⟩ := retained_data hC 5 U c S b X Z i
  refine weight_five hInv hD N₀ _ _ ha hb hc x hp hs _ (fun v => ⟨beta q v * phi K g v,?_⟩)
  rw [mul_smul,global_cast,←h,←hg]
  exact congrArg ((beta q v) • ·) (congrFun (model_smul g x).symm v)

end Five

end SelmerRank.HigherRecord
