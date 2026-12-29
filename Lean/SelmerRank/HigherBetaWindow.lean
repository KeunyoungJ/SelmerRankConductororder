import SelmerRank.HigherWindowTransfer

/-! Coordinate and local integral identities on the beta lattice. -/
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

theorem global_cast (z : GlobalTwistedVectors (twist t)) (v : FinitePrime K) :
    (LocalIntegers v).subtype ∘ globalRecord t z v = twist t v (model z.val v) := rfl

theorem global_integral (f : ∀ v : FinitePrime K, (Fin d → LocalField v) → Fin d → LocalField v)
    (h : ∀ v x, f v x = twist t v x) (y : Fin d → K) :
    (∀ v, localVectorIntegral v (f v (model y v))) ↔
      ∀ v, localVectorIntegral v (twist t v (algebraMap K (LocalField v) ∘ y)) := by
  exact forall_congr' fun v => by rw [h,model]

local instance atFinite (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

local instance atArch (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

variable {J : Type} [Fintype J] (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b : ℝ)
    (hb : 0 < b) (hS : wildPlaces K ⊆ S)

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour
variable (q : Class K) (t : Data 20 K)
    (h : ∀ v (x : Fin 20 → LocalField v), beta q v • x = twist t v x)

include h in
theorem regular_record_four (z : GlobalTwistedVectors (twist t)) (p : Pair K)
    (hp : invFour z.val 0 = p.val.1 ∧ invFour z.val 1 = p.val.2) :
    RegularVector quadricDeltaStarData (globalRecord t z) := by
  have he := local_order quadricDeltaStarData (globalRecord t z) (24^12 * (shortCurve p).Δ)
    (mul_ne_zero (by norm_num) (shortCurve p).Δ'.ne_zero)
    (fun v => record_four p z.val hp v (beta q v) _ ((global_cast t z v).trans (h v _).symm))
  exact ⟨he.1,he.2.1⟩

include h ha hb hS in
theorem transfer_four (k : ℕ) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ X Z : ℝ, Z₀ ≤ Z →
      ∀ (x : Retained hC 4 U c S b X Z → Fin 20 → K)
        (r : Retained hC 4 U c S b X Z → Vectors K 20)
        (H : ℝ) (W : Set (QuadricWeilBeta.Arch K)) (g : QuadricWeilBeta.Arch K)
        (T : Finset (GlobalTwistedVectors (twist t)))
        (A : J → Labels K 20 k → Set (Index 20 K → ℝ)) (B : J → Set (Index 20 K → ℝ)),
      (∀ i, invFour (x i) 0 = i.1.val.val.1 ∧ invFour (x i) 1 = i.1.val.val.2) →
      (∀ i v, solubleFour (model (x i) v)) →
      (∀ i j, x i ∈ MulAction.orbit (GroupFour K) (x j) → i = j) →
      (∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/24)) →
      (∀ z : GlobalTwistedVectors (twist t), Translate actFour W H (Real.log Z/24) g z.val → z ∈ T) →
      (∀ z : GlobalTwistedVectors (twist t), ∀ j, embedding z.val ∈ B j →
        ∃ p : Pair K, invFour z.val 0 = p.val.1 ∧ invFour z.val 1 = p.val.2) →
      (∀ i, ∀ z : GlobalTwistedVectors (twist t), z.val ∈ MulAction.orbit (GroupFour K) (x i) →
        weightOf (r i) (embed z.val) g W ≤ ∑ j, if embedding z.val ∈ B j then ENNReal.ofReal (a j) else 0) →
      (∀ i, ∀ z : GlobalTwistedVectors (twist t), z.val ∈ MulAction.orbit (GroupFour K) (x i) →
        ∀ j, embedding z.val ∈ B j →
        embedding z.val ∈ A j (labels quadricDeltaStarData k (globalRecord t z)
          (S ∪ quadricDeltaStarData.activePrimes S (globalRecord t z)))) →
      (∑' i, ENNReal.ofReal (localWeight (x i)) * multiplicityFour x r W i q g) ≤
      ENNReal.ofReal (∑ z ∈ T, weightedWindow quadricDeltaStarData S k t
        (fun v => localFour v (chosenContent c)) a (Z^b) A B z) := by
  obtain ⟨Z₀,hZ₀,hu⟩ := positive_four hC U c S b hb hS
  refine ⟨Z₀,hZ₀,fun X Z hz x r H W g T A B hp hs hd hr hT hreg harch hψ => ?_⟩
  have hZ : 0 < Z := lt_of_lt_of_le (by norm_num) (hZ₀.trans hz)
  let : MulAction (GroupFour K) (Fin (19+1) → K) := QuadricAdelicAction.action K
  refine weighted_transfer (R:=GroupFour K) quadricDeltaStarData S k t (fun v => localFour v (chosenContent c))
    a (Z^b) A B actFour (fun g f => funext fun v => (HigherWeilRepresentation.four_act _ _).symm)
    W H _ g (integralFour q) (global_integral t (fun v y => beta q v • y) h)
    T hT x r (fun i => localWeight (x i)) hr hd ha (fun v y => placeWeight_range _ _ _ _ _ _) (by positivity)
    (fun z j hz' => ?_) harch hψ (fun i z hz' => ?_)
  · obtain ⟨p,he⟩ := hreg z j hz'
    exact regular_record_four q t h z p he
  · obtain ⟨l,hl⟩ := hz'
    refine hu X Z hz i (x i) (hp i) (hs i) (globalRecord t z) (fun v => ?_)
    refine ⟨beta q v * phi K l v,?_⟩
    rw [mul_smul,global_cast,← h,← hl]
    exact congrArg ((beta q v) • ·) (congrFun (model_smul l (x i)).symm v)

end Four
section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive
variable (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (q : Class K) (t : Data 50 K)
    (h : ∀ v (x : Fin 50 → LocalField v), beta q v • x = twist t v x)

include h hInv in
theorem regular_record_five (z : GlobalTwistedVectors (twist t)) (p : Pair K)
    (hp : invFive hD N₀ z.val 0 = p.val.1 ∧ invFive hD N₀ z.val 1 = p.val.2) :
    RegularVector (pfaffianScaledDiscriminantData hD) (globalRecord t z) := by
  have he := local_order (pfaffianScaledDiscriminantData hD) (globalRecord t z) (6^12 * (shortCurve p).Δ)
    (mul_ne_zero (by norm_num) (shortCurve p).Δ'.ne_zero)
    (fun v => record_five hInv hD N₀ p z.val hp v (beta q v) _ ((global_cast t z v).trans (h v _).symm))
  exact ⟨he.1,he.2.1⟩

include h hInv ha hb hS in
theorem transfer_five (k : ℕ) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ X Z : ℝ, Z₀ ≤ Z →
      ∀ (x : Retained hC 5 U c S b X Z → Fin 50 → K)
        (r : Retained hC 5 U c S b X Z → Vectors K 50)
        (H : ℝ) (W : Set (PfaffianWeilBeta.Arch K)) (g : PfaffianWeilBeta.Arch K)
        (T : Finset (GlobalTwistedVectors (twist t)))
        (A : J → Labels K 50 k → Set (Index 50 K → ℝ)) (B : J → Set (Index 50 K → ℝ)),
      (∀ i, invFive hD N₀ (x i) 0 = i.1.val.val.1 ∧ invFive hD N₀ (x i) 1 = i.1.val.val.2) →
      (∀ i v, solubleFive (model (x i) v)) →
      (∀ i j, x i ∈ MulAction.orbit (GroupFive K) (x j) → i = j) →
      (∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/60)) →
      (∀ z : GlobalTwistedVectors (twist t), Translate actFive W H (Real.log Z/60) g z.val → z ∈ T) →
      (∀ z : GlobalTwistedVectors (twist t), ∀ j, embedding z.val ∈ B j →
        ∃ p : Pair K, invFive hD N₀ z.val 0 = p.val.1 ∧ invFive hD N₀ z.val 1 = p.val.2) →
      (∀ i, ∀ z : GlobalTwistedVectors (twist t), z.val ∈ MulAction.orbit (GroupFive K) (x i) →
        weightOf (r i) (embed z.val) g W ≤ ∑ j, if embedding z.val ∈ B j then ENNReal.ofReal (a j) else 0) →
      (∀ i, ∀ z : GlobalTwistedVectors (twist t), z.val ∈ MulAction.orbit (GroupFive K) (x i) →
        ∀ j, embedding z.val ∈ B j →
        embedding z.val ∈ A j (labels (pfaffianScaledDiscriminantData hD) k (globalRecord t z)
          (S ∪ (pfaffianScaledDiscriminantData hD).activePrimes S (globalRecord t z)))) →
      (∑' i, ENNReal.ofReal (localWeight (x i)) * multiplicityFive x r W i q g) ≤
      ENNReal.ofReal (∑ z ∈ T, weightedWindow (pfaffianScaledDiscriminantData hD) S k t
        (fun v => localFive v hD N₀ (chosenContent c)) a (Z^b) A B z) := by
  obtain ⟨Z₀,hZ₀,hu⟩ := positive_five hInv hD N₀ hC U c S b hb hS
  refine ⟨Z₀,hZ₀,fun X Z hz x r H W g T A B hp hs hd hr hT hreg harch hψ => ?_⟩
  have hZ : 0 < Z := lt_of_lt_of_le (by norm_num) (hZ₀.trans hz)
  let : MulAction (GroupFive K) (Fin (49+1) → K) := PfaffianAdelicAction.action K
  refine weighted_transfer (R:=GroupFive K) (pfaffianScaledDiscriminantData hD) S k t (fun v => localFive v hD N₀ (chosenContent c))
    a (Z^b) A B actFive (fun g f => funext fun v => (HigherWeilRepresentation.five_act _ _).symm)
    W H _ g (integralFive q) (global_integral t (fun v y => beta q v • y) h)
    T hT x r (fun i => localWeight (x i)) hr hd ha (fun v y => placeWeight_range _ _ _ _ _ _) (by positivity)
    (fun z j hz' => ?_) harch hψ (fun i z hz' => ?_)
  · obtain ⟨p,he⟩ := hreg z j hz'
    exact regular_record_five hInv hD N₀ q t h z p he
  · obtain ⟨l,hl⟩ := hz'
    refine hu X Z hz i (x i) (hp i) (hs i) (globalRecord t z) (fun v => ?_)
    refine ⟨beta q v * phi K l v,?_⟩
    rw [mul_smul,global_cast,← h,← hl]
    exact congrArg ((beta q v) • ·) (congrFun (model_smul l (x i)).symm v)

end Five
end SelmerRank.HigherRecord
