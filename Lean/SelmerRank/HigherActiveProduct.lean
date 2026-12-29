import SelmerRank.HigherProductUpper
import SelmerRank.HigherGoodPlace

/-! The full density agrees almost everywhere with its restriction
to the exceptional and deep places. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K))
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)

theorem active_density (hn : 0 < n) (he : 0 < e)
    (hw : ∀ v x, 0 ≤ w v x ∧ w v x ≤ 1)
    (h : ∀ v, v ∉ S → ∀ x, D.eval x ≠ 0 → localNatOrder v (D.eval x) ≤ 1 → w v x = 1) :
    infiniteProductDensity (fun v x => ENNReal.ofReal (w v x)) =ᵐ[vectorLaw K (n+1)]
      fun x => ENNReal.ofReal (localProduct S w x (D.activePrimes S x)) := by
  filter_upwards [D.record_ae (K:=K) hn he] with x hx
  let T := S ∪ D.activePrimes S x
  let f := fun v => ENNReal.ofReal (w v (x v))
  have h₁ (v) : f v ≤ 1 := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hw v _).2
  have h₂ (v) (hv : v ∉ T) : f v = 1 := by
    have hs : v ∉ S := fun e => hv (Finset.mem_union_left _ e)
    have ho : localNatOrder v (D.eval (x v)) ≤ 1 := by
      by_contra! hp
      have hd : x v ∈ D.deepRegion v 2 := (localResidueIdeal_iff v _ _).mpr (Or.inr hp)
      exact hv (Finset.mem_union_right _ ((D.activePrimes_mem S x hx.2 v).mpr ⟨hd,hs⟩))
    simp [f,h v hs _ (hx.1 v) ho]
  rw [localProduct,ENNReal.ofReal_prod_of_nonneg (fun v _ => (hw v _).1)]
  change (⨅ R : Finset (FinitePrime K), ∏ v ∈ R, f v) = ∏ v ∈ T, f v
  apply le_antisymm (iInf_le _ T)
  apply le_iInf
  intro R
  have h₃ : (∏ v ∈ R ∪ T, f v) ≤ ∏ v ∈ R, f v :=
    Finset.prod_le_prod_of_subset_of_le_one Finset.subset_union_left (fun v _ _ => h₁ v)
  rw [←Finset.prod_subset Finset.subset_union_right (fun v _ hv => h₂ v hv)] at h₃
  exact h₃


theorem active_four (a : IntegralContent K) (hL : LowFour K)
    (hS : wildPlaces K ⊆ S) (hC : contentSupport a ⊆ S) :
    infiniteProductDensity (fun v x => ENNReal.ofReal (localFour v a x)) =ᵐ[vectorLaw K 20]
      fun x => ENNReal.ofReal (localProduct S (fun v => localFour v a) x (quadricDeltaStarData.activePrimes S x)) :=
  active_density quadricDeltaStarData S _ (by decide) (by decide) (fun _ _ => placeWeight_range _ _ _ _ _ _)
    (fun v => good_four v hL a S hS hC)

theorem active_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (a : IntegralContent K) (hL : LowFive K)
    (hS : wildPlaces K ⊆ S) (hC : contentSupport a ⊆ S) :
    infiniteProductDensity (fun v x => ENNReal.ofReal (localFive v hD N₀ a x)) =ᵐ[vectorLaw K 50]
      fun x => ENNReal.ofReal (localProduct S (fun v => localFive v hD N₀ a) x
        ((pfaffianScaledDiscriminantData hD).activePrimes S x)) :=
  active_density (pfaffianScaledDiscriminantData hD) S _ (by decide) (by decide)
    (fun _ _ => placeWeight_range _ _ _ _ _ _) (fun v => good_five v hInv hD N₀ hL a S hS hC)

end SelmerRank.HigherRecord
