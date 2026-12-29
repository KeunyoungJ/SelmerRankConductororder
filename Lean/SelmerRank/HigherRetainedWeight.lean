import SelmerRank.HigherLocalProduct

/-! Dominating the full local weight on the retained rational orbits
by the signed record upper bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant HigherSiegel HigherWeilNormalized HigherLocalModels WeilPairAdmissible
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
local instance retainedChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

def labelWeight (S : Finset (FinitePrime K))
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (ψ : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (x : AdelicVectors K (n+1)) (T : Finset (FinitePrime K)) :=
  localProduct S w x T * ψ x T

theorem label_range (S : Finset (FinitePrime K))
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ψ : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (hψ : ∀ x T, 0 ≤ ψ x T ∧ ψ x T ≤ 1)
    (x : AdelicVectors K (n+1)) (T : Finset (FinitePrime K)) :
    0 ≤ labelWeight S w ψ x T ∧ labelWeight S w ψ x T ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := product_range S w hw x T
  exact ⟨mul_nonneg h₁ (hψ x T).1,(mul_le_mul h₂ (hψ x T).2 (hψ x T).1 zero_le_one).trans_eq (one_mul _)⟩

theorem retained_data (hC : LocalConductorInput K) (m : ℕ) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b X Z : ℝ)
    (i : Retained hC m U c S b X Z) :
    i.1.val.val.1 ≠ 0 ∧ i.1.val.val.2 ≠ 0 ∧
      contentIdeal i.1.val = ((chosenContent c).val : NFFractionalIdeal K) := by
  have h := (Finset.mem_filter.mp (kept_mem hC m U c S b X Z i).1).1
  have he := (exactRawSample_mem hC (chosenContent c) X _ _).mp (Finset.mem_sdiff.mp h).1
  exact ⟨he.1,he.2.1,he.2.2.2.1⟩

theorem retained_product (D : HomogeneousDiscriminant n e) (hC : LocalConductorInput K)
    (m : ℕ) (U : ℝ → IsoClass K → ℝ) (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K))
    (b : ℝ) (hb : 0 < b) (k : K) (hk : k ≠ 0) (hS : ∀ v, v ∉ S → coeffOrder v k = 0)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ v, v ∉ S → ∀ a, D.eval a ≠ 0 → localNatOrder v (D.eval a) ≤ 1 → w v a = 1) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ X Z : ℝ, Z₀ ≤ Z → ∀ i : Retained hC m U c S b X Z,
      ∀ x : AdelicVectors K (n+1),
      (∀ v, ((D.eval (x v) : LocalIntegers v) : LocalField v) =
        algebraMap K (LocalField v) (k * (shortCurve i.1.val).Δ)) →
      ∀ ψ : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ,
      (∏ᶠ v, w v (x v)) * ψ x (D.activePrimes S x) ≤ upper D S (Z^b) (labelWeight S w ψ) x := by
  obtain ⟨Z₀,hZ₀,h⟩ := retained_upper D S hC m U c b hb k hk hS
  refine ⟨Z₀,hZ₀,fun X Z hz i x he ψ => ?_⟩
  obtain ⟨hn,hf,_⟩ := local_order D x _ (mul_ne_zero hk (shortCurve i.1.val).Δ'.ne_zero) he
  rw [←product_exact D S w x hf (fun v hv => hw v hv _ (hn v))]
  exact h X Z hz i x he (labelWeight S w ψ)


section Four
open QuadricWeilGroup
attribute [local instance] QuadricAdelicAction.action

theorem weight_upper_four (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b : ℝ) (hb : 0 < b)
    (hS : wildPlaces K ⊆ S)
    (hw : ∀ v, v ∉ S → ∀ a, quadricDeltaStarData.eval a ≠ 0 →
      localNatOrder v (quadricDeltaStarData.eval a) ≤ 1 → localFour v (chosenContent c) a = 1) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ X Z : ℝ, Z₀ ≤ Z → ∀ i : Retained hC 4 U c S b X Z,
      ∀ y : Fin 20 → K, invFour y 0 = i.1.val.val.1 ∧ invFour y 1 = i.1.val.val.2 →
      (∀ v, solubleFour (model y v)) → ∀ x : AdelicVectors K 20,
      (∀ v, ∃ g : GroupFour (LocalField v), g • model y v = (LocalIntegers v).subtype ∘ x v) →
      ∀ ψ : AdelicVectors K 20 → Finset (FinitePrime K) → ℝ,
      QuadricAdelicAction.localWeight y * ψ x (quadricDeltaStarData.activePrimes S x) ≤
        upper quadricDeltaStarData S (Z^b) (labelWeight S (fun v => localFour v (chosenContent c)) ψ) x := by
  obtain ⟨Z₀,hZ₀,h⟩ := retained_product quadricDeltaStarData hC 4 U c S b hb (24^12) (by norm_num)
    (fun v hv => (wild_factor S hS v hv).1) _ hw
  refine ⟨Z₀,hZ₀,fun X Z hz i y hp hs x he ψ => ?_⟩
  obtain ⟨ha,hb',hc⟩ := retained_data hC 4 U c S b X Z i
  rw [←weight_four _ _ ha hb' hc y hp hs x he]
  apply h X Z hz i x _ ψ
  intro v
  obtain ⟨g,hg⟩ := he v
  exact record_four _ y hp v g _ hg.symm

end Four

section Five
open PfaffianWeilGroup
attribute [local instance] PfaffianAdelicAction.action

theorem weight_upper_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b : ℝ) (hb : 0 < b)
    (hS : wildPlaces K ⊆ S)
    (hw : ∀ v, v ∉ S → ∀ a, (pfaffianScaledDiscriminantData hD).eval a ≠ 0 →
      localNatOrder v ((pfaffianScaledDiscriminantData hD).eval a) ≤ 1 → localFive v hD N₀ (chosenContent c) a = 1) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ X Z : ℝ, Z₀ ≤ Z → ∀ i : Retained hC 5 U c S b X Z,
      ∀ y : Fin 50 → K, invFive hD N₀ y 0 = i.1.val.val.1 ∧ invFive hD N₀ y 1 = i.1.val.val.2 →
      (∀ v, solubleFive (model y v)) → ∀ x : AdelicVectors K 50,
      (∀ v, ∃ g : GroupFive (LocalField v), g • model y v = (LocalIntegers v).subtype ∘ x v) →
      ∀ ψ : AdelicVectors K 50 → Finset (FinitePrime K) → ℝ,
      PfaffianAdelicAction.localWeight y * ψ x ((pfaffianScaledDiscriminantData hD).activePrimes S x) ≤
        upper (pfaffianScaledDiscriminantData hD) S (Z^b) (labelWeight S (fun v => localFive v hD N₀ (chosenContent c)) ψ) x := by
  obtain ⟨Z₀,hZ₀,h⟩ := retained_product (pfaffianScaledDiscriminantData hD) hC 5 U c S b hb (6^12) (by norm_num)
    (fun v hv => (wild_factor S hS v hv).2) _ hw
  refine ⟨Z₀,hZ₀,fun X Z hz i y hp hs x he ψ => ?_⟩
  obtain ⟨ha,hb',hc⟩ := retained_data hC 5 U c S b X Z i
  rw [←weight_five hInv hD N₀ _ _ ha hb' hc y hp hs x he]
  apply h X Z hz i x _ ψ
  intro v
  obtain ⟨g,hg⟩ := he v
  exact record_five hInv hD N₀ _ y hp v g _ hg.symm

end Five

end SelmerRank.HigherRecord
