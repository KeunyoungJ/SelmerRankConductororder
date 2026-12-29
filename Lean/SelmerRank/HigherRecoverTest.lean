import SelmerRank.HigherRecoverContent
import SelmerRank.HigherConductorCut
import SelmerRank.HigherCellCut

/-! Recover the tested pair from the actual beta lattice labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant HigherWeilNormalized HigherSiegel WeilPairAdmissible QuarticPoint
open CubicWeilFinite HigherLocalModels
variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (k : ℕ)
    (X Z : ℝ) (p : Pair K) (hp : quarticShellSlice (chosenContent c) Z (archPairOf p))
    (ha : contentIdeal p = ((chosenContent c).val : NFFractionalIdeal K))

include hp ha in
theorem tested_unit_recover
    (h : (if ((actualConductorData hC).candidateNorm (pairClass p) : ℝ) < X then (1:ℝ) else 0) = 1) :
    p ∈ tested hC (fun _ _ => 1) c X Z := by
  split at h
  · rename_i he
    exact Finset.mem_filter.mpr ⟨(pairs_mem hC c X Z p).mpr ⟨ha,hp,he⟩,rfl⟩
  · norm_num at h

include hp ha in
theorem tested_cell_recover (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (h : ind (actualCellInside R H Γ i X (pairClass p)) = 1) :
    p ∈ tested hC (fun X E => ind (actualCellInside R H Γ i X E)) c X Z := by
  have hc : actualCellInside R H Γ i X (pairClass p) := by
    by_contra hn
    simp [ind,hn] at h
  have he := (radialRecord_pos i.2.2.2.1 _ hc.2.2.2.1.1).2
  exact Finset.mem_filter.mpr ⟨(pairs_mem hC c X Z p).mpr ⟨ha,hp,(div_lt_one hc.1).mp he⟩,h⟩

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction

variable (q : Class K) (t : Data 20 K)
    (h : ∀ v (x : Fin 20 → LocalField v), beta q v • x = twist t v x)
    (z : GlobalTwistedVectors (twist t))
    (hz : invFour z.val 0 = p.val.1 ∧ invFour z.val 1 = p.val.2)

include h in
theorem recover_integral_four :
    ∃ hi : integralFour q z.val, integralModel (beta q • model z.val) hi = globalRecord t z := by
  refine ⟨(global_integral t (fun v x => beta q v • x) h z.val).mpr z.property,?_⟩
  funext v i
  exact Subtype.ext (congrFun ((global_cast t z v).trans (h v _).symm).symm i)

include h hp ha hz in
theorem recover_unit_four
    (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hk : CubicPoint.cubicConductorPrecision hC hSt hP ≤ k) (hS : wildPlaces K ⊆ S)
    (hf : conductorTest quadricDeltaStarInvariantPair 24 (chosenContent c) hC k X
      (labels quadricDeltaStarData k (globalRecord t z) (S ∪ quadricDeltaStarData.activePrimes S (globalRecord t z))) (archPairOf p) = 1) :
    p ∈ tested hC (fun _ _ => 1) c X Z := by
  obtain ⟨hi,he⟩ := recover_integral_four q t h z
  rw [←he,conductor_four _ hC hSt hP k hk S hS X p ha z.val hz q hi] at hf
  exact tested_unit_recover hC c X Z p hp ha hf

include h hp ha hz in
theorem recover_cell_four (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) (hR : LocalRootStability R)
    (hk : CubicPoint.cubicCellPrecision R H Γ i hR ≤ k) (hS : i.1.1 ⊆ S) (hX : 0 < X)
    (hf : cellTest quadricDeltaStarInvariantPair 24 R H Γ i (chosenContent c) k X
      (labels quadricDeltaStarData k (globalRecord t z) (S ∪ quadricDeltaStarData.activePrimes S (globalRecord t z))) (archPairOf p) = 1) :
    p ∈ tested hC (fun X E => ind (actualCellInside R H Γ i X E)) c X Z := by
  obtain ⟨hi,he⟩ := recover_integral_four q t h z
  obtain ⟨h₁,h₂⟩ := shell_nonzero _ p Z hp
  rw [←he,cell_four R H Γ i hR _ k hk S hS X hX p (pair_regular p h₁ h₂) ha z.val hz q hi] at hf
  exact tested_cell_recover hC c X Z p hp ha R H Γ i hf

end Four

section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction

variable (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (q : Class K) (t : Data 50 K)
    (h : ∀ v (x : Fin 50 → LocalField v), beta q v • x = twist t v x)
    (z : GlobalTwistedVectors (twist t))
    (hz : invFive hD N₀ z.val 0 = p.val.1 ∧ invFive hD N₀ z.val 1 = p.val.2)

include h in
theorem recover_integral_five :
    ∃ hi : integralFive q z.val, integralModel (beta q • model z.val) hi = globalRecord t z := by
  refine ⟨(global_integral t (fun v x => beta q v • x) h z.val).mpr z.property,?_⟩
  funext v i
  exact Subtype.ext (congrFun ((global_cast t z v).trans (h v _).symm).symm i)

include hInv h hp ha hz in
theorem recover_unit_five
    (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hk : CubicPoint.cubicConductorPrecision hC hSt hP ≤ k) (hS : wildPlaces K ⊆ S)
    (hf : conductorTest (pfaffianActualInvariantPair hD N₀) 6 (chosenContent c) hC k X
      (labels (pfaffianScaledDiscriminantData hD) k (globalRecord t z) (S ∪ (pfaffianScaledDiscriminantData hD).activePrimes S (globalRecord t z))) (archPairOf p) = 1) :
    p ∈ tested hC (fun _ _ => 1) c X Z := by
  obtain ⟨hi,he⟩ := recover_integral_five q t h z
  rw [←he,conductor_five _ hC hSt hP k hk S hS hInv hD N₀ X p ha z.val hz q hi] at hf
  exact tested_unit_recover hC c X Z p hp ha hf

include hInv h hp ha hz in
theorem recover_cell_five (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) (hR : LocalRootStability R)
    (hk : CubicPoint.cubicCellPrecision R H Γ i hR ≤ k) (hS : i.1.1 ⊆ S) (hX : 0 < X)
    (hf : cellTest (pfaffianActualInvariantPair hD N₀) 6 R H Γ i (chosenContent c) k X
      (labels (pfaffianScaledDiscriminantData hD) k (globalRecord t z) (S ∪ (pfaffianScaledDiscriminantData hD).activePrimes S (globalRecord t z))) (archPairOf p) = 1) :
    p ∈ tested hC (fun X E => ind (actualCellInside R H Γ i X E)) c X Z := by
  obtain ⟨hi,he⟩ := recover_integral_five q t h z
  obtain ⟨h₁,h₂⟩ := shell_nonzero _ p Z hp
  rw [←he,cell_five R H Γ i hR _ k hk S hS hInv hD N₀ X hX p (pair_regular p h₁ h₂) ha z.val hz q hi] at hf
  exact tested_cell_recover hC c X Z p hp ha R H Γ i hf

end Five

end SelmerRank.HigherRecord
