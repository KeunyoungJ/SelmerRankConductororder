import SelmerRank.HigherPointwiseMass

/-! The pointwise compact-body sum is bounded by the signed record
and band correction on integral beta vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField MulAction
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open HigherWeilNormalized HigherRecord HigherLocalModels WeilPairAdmissible HomogeneousDiscriminant
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {J : Pair K → Type} [∀ a, Fintype (J a)]
    {G : Type} [Group G] [MulAction G (Vectors K d)]
local instance massChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective
local instance massArchChar (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

def integralModel (z : Models K d) (h : integral z) : AdelicVectors K d :=
  fun v i => ⟨z v i,h v i⟩

def recordArch (p : (Fin d → K) → Fin 2 → K) (s : ∀ a, J a → Vectors K d)
    (T : Finset (Pair K)) (w : (Fin d → K) → ℝ) (W : Set G)
    (y : Fin d → K) (g : G) : ℝ≥0∞ :=
  latticeWeight p s T w W y g

omit [NumberField K] in
theorem recordArch_le (p : (Fin d → K) → Fin 2 → K) (s : ∀ a, J a → Vectors K d)
    (T : Finset (Pair K)) (w : (Fin d → K) → ℝ) (W : Set G)
    (a : Pair K) (ha : a ∈ T) (y : Fin d → K)
    (hp : p y 0 = a.val.1 ∧ p y 1 = a.val.2) (g : G)
    (j : J a) (t : ℝ) (ht : t ≤ w y) :
    ENNReal.ofReal t * weightOf (s a j) (embed y) g W ≤ recordArch p s T w W y g := by
  rw [recordArch,latticeWeight_eq p s T w W a ha y hp]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal ht)
    (Finset.single_le_sum (f:=fun k => weightOf (s a k) (embed y) g W)
      (fun _ _ => zero_le) (Finset.mem_univ j))

variable (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b : ℝ)

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour

def recordWeightFour (q : Class K) (Z : ℝ)
    (ψ : (Fin 20 → K) → AdelicVectors K 20 → Finset (FinitePrime K) → ℝ) (y : Fin 20 → K) : ℝ :=
  if h : integralFour q y then
    upper quadricDeltaStarData S (Z^b) (labelWeight S (fun v => localFour v (chosenContent c)) (ψ y))
      (integralModel (beta q • model y) h)
  else 0

theorem record_point_four (hb : 0 < b) (hS : wildPlaces K ⊆ S) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ X Z : ℝ, Z₀ ≤ Z →
      ∀ (x : Retained hC 4 U c S b X Z → Fin 20 → K)
        (s : ∀ a, J a → Vectors K 20) (j : ∀ i : Retained hC 4 U c S b X Z, J i.1.val)
        (H : ℝ) (W : Set (QuadricWeilBeta.Arch K)) (q : Class K) (g : QuadricWeilBeta.Arch K)
        (B : Finset (Fin 20 → K))
        (ψ : (Fin 20 → K) → AdelicVectors K 20 → Finset (FinitePrime K) → ℝ),
      (∀ i, invFour (x i) 0 = i.1.val.val.1 ∧ invFour (x i) 1 = i.1.val.val.2) →
      (∀ i v, solubleFour (model (x i) v)) →
      (∀ i k, x i ∈ MulAction.orbit (GroupFour K) (x k) → i = k) →
      (∀ i v k, ‖s i.1.val (j i) v k‖ ≤ H * height K (Real.log Z/24)) →
      (∀ y, integralFour q y → Translate actFour W H (Real.log Z/24) g y → y ∈ B) →
      (∀ i (r : GroupFour K) (h : integralFour q (r • x i)),
        let a := integralModel (beta q • model (r • x i)) h
        ψ (r • x i) a (quadricDeltaStarData.activePrimes S a) = 1) →
      (∑' i, ENNReal.ofReal (localWeight (x i)) *
        multiplicityFour x (fun i => s i.1.val (j i)) W i q g) ≤
      ∑ y ∈ B, recordArch invFour s (tested hC U c X Z) (recordWeightFour c S b q Z ψ) W y g := by
  obtain ⟨Z₀,hZ₀,h⟩ := positive_four hC U c S b hb hS
  refine ⟨Z₀,hZ₀,fun X Z hz x s j H W q g B ψ hp hs hd hr hB hψ => ?_⟩
  refine pointwise_mass actFour (fun g f => funext fun v => (HigherWeilRepresentation.four_act _ _).symm)
    W H _ g (integralFour q) B hB x (fun i => s i.1.val (j i))
    (fun i => ENNReal.ofReal (localWeight (x i))) hr hd _ (fun i y hy hi => ?_)
  obtain ⟨r,rfl⟩ := hy
  change integralFour q (r • x i) at hi
  have hq : ∀ v, ∃ l : GroupFour (LocalField v),
      l • model (x i) v = (LocalIntegers v).subtype ∘ integralModel (beta q • model (r • x i)) hi v := by
    intro v
    refine ⟨beta q v * phi K r v,?_⟩
    rw [mul_smul]
    exact congrArg ((beta q v) • ·) (congrFun (model_smul r (x i)).symm v)
  refine recordArch_le invFour s _ _ W i.1.val (kept_mem hC 4 U c S b X Z i).1 (r • x i) ?_ g (j i) _ ?_
  · rw [show invFour (r • x i) = _ from invFour_act r (x i)]
    exact hp i
  · rw [recordWeightFour,dite_eq_left hi]
    have hψ' := hψ i r hi
    have he := h X Z hz i (x i) (hp i) (hs i) _ hq (ψ (r • x i)) (hψ'.symm ▸ zero_le_one)
    rw [hψ',mul_one] at he
    exact he

end Four
section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive

def recordWeightFive (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (q : Class K) (Z : ℝ)
    (ψ : (Fin 50 → K) → AdelicVectors K 50 → Finset (FinitePrime K) → ℝ) (y : Fin 50 → K) : ℝ :=
  if h : integralFive q y then
    upper (pfaffianScaledDiscriminantData hD) S (Z^b) (labelWeight S (fun v => localFive v hD N₀ (chosenContent c)) (ψ y))
      (integralModel (beta q • model y) h)
  else 0

theorem record_point_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (hb : 0 < b) (hS : wildPlaces K ⊆ S) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ X Z : ℝ, Z₀ ≤ Z →
      ∀ (x : Retained hC 5 U c S b X Z → Fin 50 → K)
        (s : ∀ a, J a → Vectors K 50) (j : ∀ i : Retained hC 5 U c S b X Z, J i.1.val)
        (H : ℝ) (W : Set (PfaffianWeilBeta.Arch K)) (q : Class K) (g : PfaffianWeilBeta.Arch K)
        (B : Finset (Fin 50 → K))
        (ψ : (Fin 50 → K) → AdelicVectors K 50 → Finset (FinitePrime K) → ℝ),
      (∀ i, invFive hD N₀ (x i) 0 = i.1.val.val.1 ∧ invFive hD N₀ (x i) 1 = i.1.val.val.2) →
      (∀ i v, solubleFive (model (x i) v)) →
      (∀ i k, x i ∈ MulAction.orbit (GroupFive K) (x k) → i = k) →
      (∀ i v k, ‖s i.1.val (j i) v k‖ ≤ H * height K (Real.log Z/60)) →
      (∀ y, integralFive q y → Translate actFive W H (Real.log Z/60) g y → y ∈ B) →
      (∀ i (r : GroupFive K) (h : integralFive q (r • x i)),
        let a := integralModel (beta q • model (r • x i)) h
        ψ (r • x i) a ((pfaffianScaledDiscriminantData hD).activePrimes S a) = 1) →
      (∑' i, ENNReal.ofReal (localWeight (x i)) *
        multiplicityFive x (fun i => s i.1.val (j i)) W i q g) ≤
      ∑ y ∈ B, recordArch (invFive hD N₀) s (tested hC U c X Z) (recordWeightFive c S b hD N₀ q Z ψ) W y g := by
  obtain ⟨Z₀,hZ₀,h⟩ := positive_five hInv hD N₀ hC U c S b hb hS
  refine ⟨Z₀,hZ₀,fun X Z hz x s j H W q g B ψ hp hs hd hr hB hψ => ?_⟩
  refine pointwise_mass actFive (fun g f => funext fun v => (HigherWeilRepresentation.five_act _ _).symm)
    W H _ g (integralFive q) B hB x (fun i => s i.1.val (j i))
    (fun i => ENNReal.ofReal (localWeight (x i))) hr hd _ (fun i y hy hi => ?_)
  obtain ⟨r,rfl⟩ := hy
  change integralFive q (r • x i) at hi
  have hq : ∀ v, ∃ l : GroupFive (LocalField v),
      l • model (x i) v = (LocalIntegers v).subtype ∘ integralModel (beta q • model (r • x i)) hi v := by
    intro v
    refine ⟨beta q v * phi K r v,?_⟩
    rw [mul_smul]
    exact congrArg ((beta q v) • ·) (congrFun (model_smul r (x i)).symm v)
  refine recordArch_le (invFive hD N₀) s _ _ W i.1.val (kept_mem hC 5 U c S b X Z i).1 (r • x i) ?_ g (j i) _ ?_
  · rw [show invFive hD N₀ (r • x i) = _ from invFive_act hInv hD N₀ r (x i)]
    exact hp i
  · rw [recordWeightFive,dite_eq_left hi]
    have hψ' := hψ i r hi
    have he := h X Z hz i (x i) (hp i) (hs i) _ hq (ψ (r • x i)) (hψ'.symm ▸ zero_le_one)
    rw [hψ',mul_one] at he
    exact he

end Five

end SelmerRank.HigherSiegel
