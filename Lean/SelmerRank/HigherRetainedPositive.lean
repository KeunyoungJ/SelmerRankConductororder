import SelmerRank.HigherRetainedWeight

/-! A retained upper bound using nonnegative tests only.
At the retained sample, omitted local factors can only decrease
the product. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField Filter Function
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant HigherSiegel HigherWeilNormalized HigherLocalModels WeilPairAdmissible
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
local instance positiveChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

omit [NumberField K] in
theorem finite_product_upper (f : FinitePrime K → ℝ) (T : Finset (FinitePrime K))
    (h : ∀ v, 0 ≤ f v ∧ f v ≤ 1) (hf : ∀ᶠ v in cofinite, f v = 1) :
    (∏ᶠ v, f v) ≤ ∏ v ∈ T, f v := by
  let g := fun v => if v ∈ T then f v else 1
  have hg : HasFiniteMulSupport g := T.finite_toSet.subset fun v hv =>
    by_contra fun hn => hv (ite_eq_right hn)
  have hf' : HasFiniteMulSupport f := eventually_cofinite.mp hf
  have hfg : f ≤ g := by
    intro v
    dsimp only [g]
    split
    · exact le_rfl
    · exact (h v).2
  refine (finprod_le_finprod₀ hf' (fun v => (h v).1) hg hfg).trans_eq ?_
  rw [finprod_eq_finsetProd_of_mulSupport_subset g (s:=T) (fun v hv => by_contra fun hn => hv (ite_eq_right hn))]
  exact Finset.prod_congr rfl fun v hv => ite_eq_left hv

theorem retained_positive (D : HomogeneousDiscriminant n e) (hC : LocalConductorInput K)
    (m : ℕ) (U : ℝ → IsoClass K → ℝ) (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K))
    (b : ℝ) (hb : 0 < b) (k : K) (hk : k ≠ 0) (hS : ∀ v, v ∉ S → coeffOrder v k = 0)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ X Z : ℝ, Z₀ ≤ Z → ∀ i : Retained hC m U c S b X Z,
      ∀ x : AdelicVectors K (n+1),
      (∀ v, ((D.eval (x v) : LocalIntegers v) : LocalField v) =
        algebraMap K (LocalField v) (k * (shortCurve i.1.val).Δ)) →
      (∀ᶠ v in cofinite, w v (x v) = 1) →
      ∀ ψ : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ,
      0 ≤ ψ x (D.activePrimes S x) →
      (∏ᶠ v, w v (x v)) * ψ x (D.activePrimes S x) ≤ upper D S (Z^b) (labelWeight S w ψ) x := by
  obtain ⟨Z₀,hZ₀,h⟩ := retained_upper D S hC m U c b hb k hk hS
  refine ⟨Z₀,hZ₀,fun X Z hz i x he hf ψ hψ => ?_⟩
  exact (mul_le_mul_of_nonneg_right (finite_product_upper _ _ (fun v => hw v (x v)) hf) hψ).trans
    (h X Z hz i x he (labelWeight S w ψ))


section Four
open QuadricWeilGroup
attribute [local instance] QuadricAdelicAction.action

theorem positive_four (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b : ℝ) (hb : 0 < b)
    (hS : wildPlaces K ⊆ S) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ X Z : ℝ, Z₀ ≤ Z → ∀ i : Retained hC 4 U c S b X Z,
      ∀ y : Fin 20 → K, invFour y 0 = i.1.val.val.1 ∧ invFour y 1 = i.1.val.val.2 →
      (∀ v, solubleFour (model y v)) → ∀ x : AdelicVectors K 20,
      (∀ v, ∃ g : GroupFour (LocalField v), g • model y v = (LocalIntegers v).subtype ∘ x v) →
      ∀ ψ : AdelicVectors K 20 → Finset (FinitePrime K) → ℝ,
      0 ≤ ψ x (quadricDeltaStarData.activePrimes S x) →
      QuadricAdelicAction.localWeight y * ψ x (quadricDeltaStarData.activePrimes S x) ≤
        upper quadricDeltaStarData S (Z^b) (labelWeight S (fun v => localFour v (chosenContent c)) ψ) x := by
  obtain ⟨Z₀,hZ₀,h⟩ := retained_positive quadricDeltaStarData hC 4 U c S b hb (24^12) (by norm_num)
    (fun v hv => (wild_factor S hS v hv).1) (fun v => localFour v (chosenContent c))
    (fun v a => placeWeight_range _ _ _ _ _ _)
  refine ⟨Z₀,hZ₀,fun X Z hz i y hp hs x he ψ hψ => ?_⟩
  obtain ⟨ha,hb',hc⟩ := retained_data hC 4 U c S b X Z i
  rw [←weight_four _ _ ha hb' hc y hp hs x he]
  refine h X Z hz i x (fun v => ?_) ?_ ψ hψ
  · obtain ⟨g,hg⟩ := he v
    exact record_four _ y hp v g _ hg.symm
  · have hd := discr_four y (by rw [regular,hp.1,hp.2]; exact i.1.val.property)
    filter_upwards [model_eventually y,coeffOrder_cofinite (quadricDiscriminant y)] with v hv hv'
    obtain ⟨g,hg⟩ := he v
    have h₀ := local_four_mass v (chosenContent c) y (x v) g hg
    have h₁ := record_four _ y hp v g _ hg.symm
    have h₂ : quadricDeltaStarData.eval (x v) ≠ 0 := by
      intro e
      rw [e,ZeroMemClass.coe_zero] at h₁
      exact (map_ne_zero _).mpr (mul_ne_zero (by norm_num) (shortCurve i.1.val).Δ'.ne_zero) h₁.symm
    have h₃ : content quadricDeltaStarInvariantPair v
        (localNatOrder v 24 + (contentAt (chosenContent c) v).toNat) (x v) := by
      have hi := invFour_act g (model y v)
      change invFour (g • model y v) = _ at hi
      rw [hg] at hi
      apply content_of_pair v _ _ i.1.val ha hb' _ hc 24 (by decide)
      · norm_num
        rw [←hp.1]
        refine (congrFun hi 0).trans ?_
        simp [invFour,model,Function.comp_def,←IntegralInvariantDiscriminant.evalA_map,map_ofNat]
      · norm_num
        rw [←hp.2]
        refine (congrFun hi 1).trans ?_
        simp [invFour,model,Function.comp_def,←IntegralInvariantDiscriminant.evalB_map,map_ofNat]
    rw [h₀ h₂ h₃ (hg ▸ quadric_invariant g _ (hs v)),
      (QuadricAdelicAction.local_card v y hd).2 hv hv',Nat.cast_one,div_one]

end Four

section Five
open PfaffianWeilGroup
attribute [local instance] PfaffianAdelicAction.action

theorem positive_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b : ℝ) (hb : 0 < b)
    (hS : wildPlaces K ⊆ S) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ X Z : ℝ, Z₀ ≤ Z → ∀ i : Retained hC 5 U c S b X Z,
      ∀ y : Fin 50 → K, invFive hD N₀ y 0 = i.1.val.val.1 ∧ invFive hD N₀ y 1 = i.1.val.val.2 →
      (∀ v, solubleFive (model y v)) → ∀ x : AdelicVectors K 50,
      (∀ v, ∃ g : GroupFive (LocalField v), g • model y v = (LocalIntegers v).subtype ∘ x v) →
      ∀ ψ : AdelicVectors K 50 → Finset (FinitePrime K) → ℝ,
      0 ≤ ψ x ((pfaffianScaledDiscriminantData hD).activePrimes S x) →
      PfaffianAdelicAction.localWeight y * ψ x ((pfaffianScaledDiscriminantData hD).activePrimes S x) ≤
        upper (pfaffianScaledDiscriminantData hD) S (Z^b) (labelWeight S (fun v => localFive v hD N₀ (chosenContent c)) ψ) x := by
  obtain ⟨Z₀,hZ₀,h⟩ := retained_positive (pfaffianScaledDiscriminantData hD) hC 5 U c S b hb (6^12) (by norm_num)
    (fun v hv => (wild_factor S hS v hv).2) (fun v => localFive v hD N₀ (chosenContent c))
    (fun v a => placeWeight_range _ _ _ _ _ _)
  refine ⟨Z₀,hZ₀,fun X Z hz i y hp hs x he ψ hψ => ?_⟩
  obtain ⟨ha,hb',hc⟩ := retained_data hC 5 U c S b X Z i
  rw [←weight_five hInv hD N₀ _ _ ha hb' hc y hp hs x he]
  refine h X Z hz i x (fun v => ?_) ?_ ψ hψ
  · obtain ⟨g,hg⟩ := he v
    exact record_five hInv hD N₀ _ y hp v g _ hg.symm
  · have hd := discr_five hD N₀ y (by rw [regular,hp.1,hp.2]; exact i.1.val.property)
    filter_upwards [model_eventually y,coeffOrder_cofinite (pfaffianDiscriminant y)] with v hv hv'
    obtain ⟨g,hg⟩ := he v
    have h₀ := local_five_mass v hD N₀ (chosenContent c) y (x v) g hg
    have h₁ := record_five hInv hD N₀ _ y hp v g _ hg.symm
    have h₂ : (pfaffianScaledDiscriminantData hD).eval (x v) ≠ 0 := by
      intro e
      rw [e,ZeroMemClass.coe_zero] at h₁
      exact (map_ne_zero _).mpr (mul_ne_zero (by norm_num) (shortCurve i.1.val).Δ'.ne_zero) h₁.symm
    have h₃ : content (pfaffianActualInvariantPair hD N₀) v
        (localNatOrder v 6 + (contentAt (chosenContent c) v).toNat) (x v) := by
      have hi := invFive_act hInv hD N₀ g (model y v)
      change invFive hD N₀ (g • model y v) = _ at hi
      rw [hg] at hi
      apply content_of_pair v _ _ i.1.val ha hb' _ hc 6 (by decide)
      · norm_num
        rw [←hp.1]
        refine (congrFun hi 0).trans ?_
        simp [invFive,model,Function.comp_def,←IntegralInvariantDiscriminant.evalA_map,map_ofNat]
      · norm_num
        rw [←hp.2]
        refine (congrFun hi 1).trans ?_
        simp [invFive,model,Function.comp_def,←IntegralInvariantDiscriminant.evalB_map,map_ofNat]
    rw [h₀ h₂ h₃ (hg ▸ pfaffian_invariant g _ (hs v)),
      (PfaffianAdelicAction.local_card v hInv y hd).2 hv hv',Nat.cast_one,div_one]

end Five

end SelmerRank.HigherRecord
