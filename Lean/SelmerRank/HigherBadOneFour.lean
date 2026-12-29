import SelmerRank.HigherBadPowersFour

/-! A single content class and beta class have a uniform error
bound after averaging and clearing the exceptional points. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant WeilPairAdmissible QuarticPoint
open CubicWeilFinite HigherLocalModels CubicWeilUnfold HigherWeilLattice QuarticArchChart
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFour.finite
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour
variable {K : Type} [Field K] [NumberField K] {k d : ℕ} {b ε s β η : ℝ}
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K))

local instance badOneFourAction : MulAction (GroupFour K) (Fin (19+1) → K) := QuadricAdelicAction.action K

theorem bad_estimate_one_four (hW : WeilPGL2Input K) (hBW : BarroeroWidmerInput)
    (hA : OpenAITheoremAForFixedExtension K)
    (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hS : wildPlaces K ∪ contentSupport (chosenContent c) ⊆ S)
    (hLow : LowFour K) (hb : BadPowers 20 24 (Module.finrank ℚ K) k d b ε s β η)
    (D : ∀ q : Class K, CoverFour q) (q : Class K)
    (F : Set (QuadricWeilBeta.Arch K)) (hF : IsFundamentalDomain (gammaFour q) F (gauge K))
    (hfin : gauge K F ≠ ⊤)
    (h : ClassGroup (𝓞 K) → ℝ → BranchFour K → QuadricWeilBeta.Arch K)
    (H : ℝ) (hH : 0 < H)
    (hr : ∀ c Z, 0 < Z → ∀ (s : BranchFour K) p, quarticShellSlice (chosenContent c) Z p →
        mixedPair p ∈ tupleBase s.1 → ∀ v i,
          ‖(h c Z s • sectionAt (sectionsFour s.1 s.2) p) v i‖ ≤ H * height K (Real.log Z/24))
    (f : ℝ → Labels K 20 k → ArchPair K → ℝ)
    (hTest : ∀ X Z, 0 < X → ∀ (t : Data 20 K), (∀ v (u : Fin 20 → LocalField v), beta q v • u = twist t v u) →
      ∀ (p : Pair K) (z : GlobalTwistedVectors (twist t)),
      quarticShellSlice (chosenContent c) Z (archPairOf p) →
      contentIdeal p = ((chosenContent c).val : NFFractionalIdeal K) →
      (invFour z.val 0 = p.val.1 ∧ invFour z.val 1 = p.val.2) →
      f X (labels quadricDeltaStarData k (globalRecord t z)
        (S ∪ quadricDeltaStarData.activePrimes S (globalRecord t z))) (archPairOf p) = 1 →
      p ∈ tested hC U c X Z)
    (u : 𝓞 K) (hu : (u:K) ≠ 0) (A : ℝ) (hA₀ : 0 ≤ A)
    (huS : ∀ v ∈ S, 1 ≤ coeffOrder v (u:K))
    (hc : ∀ y, integralFour q y → ∃ z : Fin 20 → 𝓞 K, ∀ i, (z i:K) = (u:K)*y i)
    (hO : ∀ (p : Pair K) (P : (Fin 20 → K) → Prop) (Z L : ℝ), 0 < Z → 0 ≤ L →
      (∀ x, P x → integralFour q x ∧ invFour x 0 = p.val.1 ∧ invFour x 1 = p.val.2) →
      (∀ x, P x → ∀ z : Fin 20 → 𝓞 K, (∀ j, (z j:K) = (u:K)*x j) →
        orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K (quadricDeltaStarData.eval z))) ≤ Z ∧
        ((quadricDeltaStarData.badIdeal z).val.absNorm:ℝ) ≤ L) →
      Finite (modelOrbits (rationalFour q) P) ∧ (Nat.card (modelOrbits (rationalFour q) P):ℝ) ≤
        A * L^d * Z^η) :
    ∃ C Z₀ : ℝ, 0 ≤ C ∧ 2 ≤ Z₀ ∧ ∀ X Z : ℝ, 0 < X → Z₀ ≤ Z →
        ∀ (x : Retained hC 4 U c S b X Z → Fin 20 → K),
          (∀ i, ∃ t : GroupFour (AlgebraicClosure K), Transporter (actualTranslationFour (shortCurve i.1.val))
            (retainedCocycle 4 hC U c S b X Z i) (x i) t) →
        ∀ t : Data 20 K, (∀ v (u : Fin 20 → LocalField v), beta q v • u = twist t v u) →
        ∀ P : Finset (GlobalTwistedVectors (twist t)),
        let A := fun (g : QuadricWeilBeta.Arch K) (j : LayerFour K) l => windowFour (h c Z) g (pivotFour K)
          (cutDomain (chosenContent c) Z (f X) (some l)) j
        let B := fun (g : QuadricWeilBeta.Arch K) (j : LayerFour K) => windowFour (h c Z) g (pivotFour K)
          (cutDomain (chosenContent c) Z (f X) none) j
        ∃ E : QuadricWeilBeta.Arch K → ℝ≥0∞,
          (∀ g ∈ F ∩ bodyCoreFour D Z ε q,
            ENNReal.ofReal (badCount (n:=19) (e:=24) (R:=GroupFour K) quadricDeltaStarData S k t
              (fun v => localFour v (chosenContent c)) (fun j : LayerFour K => (branchCount j.1.1:ℝ)⁻¹) (A g) (B g)
              (Z^b) x P) ≤ E g) ∧
          (∫⁻ g in F ∩ bodyCoreFour D Z ε q,E g ∂gauge K) ≤ ENNReal.ofReal (C*Z^(badExponent 24 (Module.finrank ℚ K) b β))
 := by
  have h6 : ∀ v : FinitePrime K, v ∉ quadricDeltaStarData.exceptionalPlaces K → (6:𝓞 K) ∉ v.asIdeal :=
    fun v hv h₆ => hv (quadricDiscriminantData.scale_exceptional_wild 314928 (by decide) (by decide) v h₆)
  obtain ⟨B,M,Z₀,hB,hM,hZ₀,he⟩ := bad_pairs quadricDeltaStarInvariantPair hC U c S h6 hBW hA hSt hP hS
    4 (torsion_pairs_four hC c) (clearingFourUnit u hu ^ 2) hb
  obtain ⟨R,hR,hr'⟩ := bad_body_box_four (k:=k) (ε:=ε) D h H hH hr q u
  obtain ⟨L,N,Y,hL,hN,hY,hboxes⟩ := bad_boxes_four hb R hR
  let := gauge_haar hW
  have hw : gauge K (pivotFour K)⁻¹ ≠ ⊤ := by
    rw [gauge_inv hW]
    exact pivot_four.1.measure_lt_top.ne
  obtain ⟨C,hC₀,hbound⟩ := bad_average_power (by decide) (Module.finrank_pos (R:=ℚ) (M:=K))
    hb L N B M A hL hN hB hM hA₀ (gauge K F) (↑(∑ σ : ArchSectionLabels K,branchCount σ):ℝ≥0∞)
    (gauge K (pivotFour K)⁻¹) hfin (ENNReal.natCast_ne_top _) hw
  let a := 2 * ∑ j : LayerFour K, (branchCount j.1.1:ℝ)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  let D₀ := a * (Fintype.card (LayerFour K):ℝ)
  refine ⟨D₀*C,max Z₀ Y,by unfold D₀; positivity,hZ₀.trans (le_max_left _ _),?_⟩
  intro X Z hX hZ x ht t ht' P A' B'
  have hz : 1 ≤ Z := by linarith [hZ₀.trans ((le_max_left _ _).trans hZ)]
  have hz' := zero_lt_one.trans_le hz
  obtain ⟨T,hT,hT'⟩ := he X Z ((le_max_left _ _).trans hZ)
  let T' := T.filter fun p => quarticShellSlice (chosenContent c) Z (archPairOf p)
  have hT₀ : (T'.card:ℝ) ≤ M*Z^(5/6-b/104) :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hT
  have horbit := bad_pairs_four (β:=β) c q u hu A hO Z B hz' hB T
    (fun p y hd hp hs => (hT' p y hd hp hs).1)
  obtain ⟨hE,hN'⟩ := hboxes Z ((le_max_right _ _).trans hZ)
  obtain ⟨v,hv,hcard,hint⟩ := bad_count_four hC U c S b X Z hW D ε k hLow
    (fun _ ht => hS (Finset.mem_union_left _ ht)) (fun _ ht => hS (Finset.mem_union_right _ ht))
    q t ht' u hu huS hc x ht (f X) (hTest X Z hX t ht') F hF (h c Z) (Z^β)
    (R*Z^(boxExponent 24 (Module.finrank ℚ K) ε)) (A*(Z^β)^d*(B*Z)^η) T'
    (fun p y hd hp hs hl he => Finset.mem_filter.mpr ⟨(hT' p y hd hp hs).2 hl he,hs⟩)
    horbit (hr' c Z hz hb.window.eps_pos.le (f X)) P hE
  refine ⟨fun g => ENNReal.ofReal a * v g,fun g hg => ?_,?_⟩
  · unfold badCount
    rw [ENNReal.ofReal_mul ha,ENNReal.ofReal_natCast]
    exact mul_le_mul_right (hcard g hg) _
  rw [lintegral_const_mul _ hv,show D₀*C*Z^(badExponent 24 (Module.finrank ℚ K) b β) =
      a*((Fintype.card (LayerFour K):ℝ)*(C*Z^(badExponent 24 (Module.finrank ℚ K) b β))) by unfold D₀; ring,
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact mul_le_mul_right (hint.trans (mul_le_mul_right (hbound Z hz _ _ hN' hT₀) _)) _

end SelmerRank.HigherRecord
