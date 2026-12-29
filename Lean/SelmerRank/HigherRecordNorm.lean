import SelmerRank.HigherRecordHaar
import SelmerRank.HigherBodyShell
import SelmerRank.HigherLocalIntegral
import SelmerRank.RawRecordWeightedTail

/-! Record norm on the integral beta lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField Filter
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant HigherWeilNormalized HigherSiegel
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K))

theorem record_cofinite (p : Pair K) :
    ∀ᶠ v in cofinite, rawRecordOrder S p v = 0 := by
  filter_upwards [ordPrime_cofinite (shortCurve p).Δ'] with v hv
  simp [rawRecordOrder,rawDiscOrder,hv]

theorem local_order (x : AdelicVectors K (n+1)) (t : K) (ht : t ≠ 0)
    (h : ∀ v, ((D.eval (x v) : LocalIntegers v) : LocalField v) = algebraMap K (LocalField v) t) :
    (∀ v, D.eval (x v) ≠ 0) ∧ {v : FinitePrime K | x v ∈ D.deepRegion v 2}.Finite ∧
      ∀ v, (localNatOrder v (D.eval (x v)):ℤ) = coeffOrder v t := by
  have hn (v : FinitePrime K) : D.eval (x v) ≠ 0 := by
    intro hz
    have he := h v
    rw [hz,ZeroMemClass.coe_zero] at he
    exact (map_ne_zero _).mpr ht he.symm
  have ho (v : FinitePrime K) : (localNatOrder v (D.eval (x v)):ℤ) = coeffOrder v t := by
    have hu := localNatOrder_val v _ (hn v)
    rw [h,localValuation_algebraMap_exp v ht,residueThreshold,WithZero.exp_injective.eq_iff] at hu
    omega
  refine ⟨hn,(eventually_cofinite.mp (coeffOrder_cofinite t)).subset ?_,ho⟩
  intro v hv he
  have hle := ((localResidueIdeal_iff v 2 _).mp hv).resolve_left (hn v)
  have hu := ho v
  omega

theorem size_le (x : AdelicVectors K (n+1)) (p : Pair K) (k : K) (hk : k ≠ 0)
    (hs : ∀ v, v ∉ S → coeffOrder v k = 0)
    (h : ∀ v, ((D.eval (x v) : LocalIntegers v) : LocalField v) =
      algebraMap K (LocalField v) (k * (shortCurve p).Δ)) :
    size D S x (D.activePrimes S x) ≤ orderProduct (fun v => coeffOrder v k) * rawRecordNorm S p := by
  have hd := (shortCurve p).Δ'.ne_zero
  obtain ⟨hn,hfin,ho⟩ := local_order D x _ (mul_ne_zero hk hd) h
  let T := D.activePrimes S x
  change ((idealOfOrders (D.selectedOrder S x T)).absNorm:ℝ) ≤ _
  rw [idealOfOrders_norm _ (D.selectedOrder_cofinite S x T),rawRecordNorm,
    ←orderProduct_add _ _ (coeffOrder_cofinite k) (record_cofinite S p)]
  refine orderProduct_mono _ _ ((D.selectedOrder_cofinite S x T).mono fun v hv => by rw [hv]; rfl)
    (((coeffOrder_cofinite k).and (record_cofinite S p)).mono fun v hv => by simp [hv.1,hv.2]) fun v => ?_
  have he := ho v
  rw [coeffOrder_mul v hk hd,coeffOrder_unit v (shortCurve p).Δ'] at he
  change _ = coeffOrder v k + rawDiscOrder p v at he
  rw [selectedOrder,rawRecordOrder]
  by_cases hv : v ∈ S
  · rw [ite_eq_left (Finset.mem_union_left _ hv),ite_eq_left (Or.inl hv)]
    exact he.le
  rw [hs v hv] at he ⊢
  by_cases hT : v ∈ T
  · have hl := (D.activePrimes_mem S x hfin v).mp hT
    have hle := ((localResidueIdeal_iff v 2 _).mp hl.1).resolve_left (hn v)
    rw [ite_eq_left (Finset.mem_union_right _ hT),ite_eq_left (Or.inr (by omega))]
    exact he.le
  rw [ite_eq_right (by simp [hv,hT])]
  split <;> omega

theorem scaled_cut (b k : ℝ) (hb : 0 < b) (hk : 0 < k) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ Z ≥ Z₀, k * (2*Z)^(b/2) ≤ Z^b := by
  let a := k * 2^(b/2)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨max 2 (a^(2/b)),le_max_left _ _,fun Z hz => ?_⟩
  have hZ : 0 < Z := by linarith [(le_max_left 2 (a^(2/b))).trans hz]
  have ht := Real.rpow_le_rpow (by positivity : 0 ≤ a^(2/b))
    ((le_max_right 2 (a^(2/b))).trans hz) (show 0 ≤ b/2 by positivity)
  rw [←Real.rpow_mul ha.le,show 2/b*(b/2)=1 by field_simp,Real.rpow_one] at ht
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hZ.le,←mul_assoc]
  rw [show Z^b = Z^(b/2)*Z^(b/2) by rw [←Real.rpow_add hZ]; congr 1; ring]
  exact mul_le_mul_of_nonneg_right ht (by positivity)

theorem retained_upper (hC : LocalConductorInput K) (m : ℕ) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (b : ℝ) (hb : 0 < b)
    (k : K) (hk : k ≠ 0) (hs : ∀ v, v ∉ S → coeffOrder v k = 0) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ X Z : ℝ, Z₀ ≤ Z →
      ∀ i : Retained hC m U c S b X Z, ∀ x : AdelicVectors K (n+1),
      (∀ v, ((D.eval (x v) : LocalIntegers v) : LocalField v) =
        algebraMap K (LocalField v) (k * (shortCurve i.1.val).Δ)) →
      ∀ f : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ,
        f x (D.activePrimes S x) ≤ upper D S (Z^b) f x := by
  have h₁ := orderProduct_pos _ (coeffOrder_cofinite k)
  have h₂ := orderProduct_pos _ (recordFixedOrder_cofinite (chosenContent c) S)
  obtain ⟨Z₀,hZ₀,hz⟩ := scaled_cut b _ hb (mul_pos h₁ h₂)
  refine ⟨Z₀,hZ₀,fun X Z hZ i x he f => upper_small D S _ f x ?_⟩
  refine (size_le D S x _ k hk hs he).trans ?_
  refine (mul_le_mul_of_nonneg_left (kept_mem hC m U c S b X Z i).2 h₁.le).trans ?_
  rw [←mul_assoc]
  exact hz Z hZ

section Four
open QuadricWeilGroup QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action
local instance ch (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem record_four (p : Pair K) (x : Fin 20 → K)
    (hp : invFour x 0 = p.val.1 ∧ invFour x 1 = p.val.2)
    (v : FinitePrime K) (g : GroupFour (LocalField v)) (z : Fin 20 → LocalIntegers v)
    (hz : (LocalIntegers v).subtype ∘ z = g • WeilPairAdmissible.model x v) :
    ((quadricDeltaStarData.eval z : LocalIntegers v) : LocalField v) =
      algebraMap K (LocalField v) (24^12 * (shortCurve p).Δ) := by
  have h : quadricDeltaStarData.eval x = 24^12 * (shortCurve p).Δ := by
    rw [quadricDeltaStarInvariantPair.eval_formula,shortCurve_discriminant,←hp.1,←hp.2]
    simp only [invFour,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  rw [←h,quadricDeltaStarData_eval,quadricDeltaStarData_eval,Subring.coe_mul]
  change (LocalIntegers v).subtype (314928 * _) = _
  change (fun i => (LocalIntegers v).subtype (z i)) = _ at hz
  rw [map_mul,quadricDiscriminant_map,hz,smul_disc,map_mul,quadricDiscriminant_map]
  simp only [map_ofNat]
  rfl

end Four

section Five
open PfaffianWeilGroup PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action
local instance chFive (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem record_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (p : Pair K) (x : Fin 50 → K)
    (hp : invFive hD N₀ x 0 = p.val.1 ∧ invFive hD N₀ x 1 = p.val.2)
    (v : FinitePrime K) (g : GroupFive (LocalField v)) (z : Fin 50 → LocalIntegers v)
    (hz : (LocalIntegers v).subtype ∘ z = g • WeilPairAdmissible.model x v) :
    (((pfaffianScaledDiscriminantData hD).eval z : LocalIntegers v) : LocalField v) =
      algebraMap K (LocalField v) (6^12 * (shortCurve p).Δ) := by
  have h : (pfaffianScaledDiscriminantData hD).eval x = 6^12 * (shortCurve p).Δ := by
    rw [(pfaffianActualInvariantPair hD N₀).eval_formula,shortCurve_discriminant,←hp.1,←hp.2]
    simp only [invFive,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  rw [←h,pfaffianScaledDiscriminantData_eval,pfaffianScaledDiscriminantData_eval,Subring.coe_mul]
  change (LocalIntegers v).subtype (68024448 * _) = _
  change (fun i => (LocalIntegers v).subtype (z i)) = _ at hz
  rw [map_mul,pfaffianDiscriminant_map,hz,smul_disc hInv,map_mul,pfaffianDiscriminant_map]
  simp only [map_ofNat]
  rfl

end Five

section Four
open QuadricWeilGroup
attribute [local instance] QuadricAdelicAction.action
local instance chFour (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem retained_four (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (b : ℝ) (hb : 0 < b)
    (hs : ∀ v, v ∉ S → coeffOrder v (24^12:K) = 0) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ X Z : ℝ, Z₀ ≤ Z →
      ∀ i : Retained hC 4 U c S b X Z, ∀ y : Fin 20 → K,
      invFour y 0 = i.1.val.val.1 ∧ invFour y 1 = i.1.val.val.2 →
      ∀ x : AdelicVectors K 20,
      (∀ v, ∃ g : GroupFour (LocalField v), (LocalIntegers v).subtype ∘ x v =
        g • WeilPairAdmissible.model y v) →
      ∀ f : AdelicVectors K 20 → Finset (FinitePrime K) → ℝ,
        f x (quadricDeltaStarData.activePrimes S x) ≤ upper quadricDeltaStarData S (Z^b) f x := by
  obtain ⟨Z₀,hZ₀,h⟩ := retained_upper quadricDeltaStarData S hC 4 U c b hb _ (by norm_num) hs
  refine ⟨Z₀,hZ₀,fun X Z hz i y hy x hx => h X Z hz i x fun v => ?_⟩
  obtain ⟨g,hg⟩ := hx v
  exact record_four _ y hy v g _ hg

end Four

section Five
open PfaffianWeilGroup
attribute [local instance] PfaffianAdelicAction.action
local instance chFive' (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem retained_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (b : ℝ) (hb : 0 < b)
    (hs : ∀ v, v ∉ S → coeffOrder v (6^12:K) = 0) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ X Z : ℝ, Z₀ ≤ Z →
      ∀ i : Retained hC 5 U c S b X Z, ∀ y : Fin 50 → K,
      invFive hD N₀ y 0 = i.1.val.val.1 ∧ invFive hD N₀ y 1 = i.1.val.val.2 →
      ∀ x : AdelicVectors K 50,
      (∀ v, ∃ g : GroupFive (LocalField v), (LocalIntegers v).subtype ∘ x v =
        g • WeilPairAdmissible.model y v) →
      ∀ f : AdelicVectors K 50 → Finset (FinitePrime K) → ℝ,
        f x ((pfaffianScaledDiscriminantData hD).activePrimes S x) ≤
          upper (pfaffianScaledDiscriminantData hD) S (Z^b) f x := by
  obtain ⟨Z₀,hZ₀,h⟩ := retained_upper (pfaffianScaledDiscriminantData hD) S hC 5 U c b hb _
    (by norm_num) hs
  refine ⟨Z₀,hZ₀,fun X Z hz i y hy x hx => h X Z hz i x fun v => ?_⟩
  obtain ⟨g,hg⟩ := hx v
  exact record_five hInv hD N₀ _ y hy v g _ hg

end Five

end SelmerRank.HigherRecord
