import SelmerRank.HigherBadPowersFive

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
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFive.finite
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive
variable {K : Type} [Field K] [NumberField K] {k d : ℕ} {b ε s β η : ℝ}
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K))

local instance badOneFiveAction : MulAction (GroupFive K) (Fin (49+1) → K) := PfaffianAdelicAction.action K

theorem bad_estimate_one_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (hHo : BhargavaHoPfaffianOrbit)
    (hW : WeilPGL2Input K) (hBW : BarroeroWidmerInput)
    (hA : OpenAITheoremAForFixedExtension K)
    (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hS : wildPlaces K ∪ contentSupport (chosenContent c) ⊆ S)
    (hLow : LowFive K) (hb : BadPowers 50 60 (Module.finrank ℚ K) k d b ε s β η)
    (D : ∀ q : Class K, CoverFive q) (q : Class K)
    (F : Set (PfaffianWeilBeta.Arch K)) (hF : IsFundamentalDomain (gammaFive q) F (gauge K))
    (hfin : gauge K F ≠ ⊤)
    (h : ClassGroup (𝓞 K) → ℝ → PfaffianWeilBeta.Arch K)
    (H : ℝ) (hH : 0 < H)
    (hr : ∀ c Z, 0 < Z → ∀ p, quarticShellSlice (chosenContent c) Z p →
        ∀ v i,
          ‖(h c Z • sectionAt (sectionsFive K) p) v i‖ ≤ H * height K (Real.log Z/60))
    (f : ℝ → Labels K 50 k → ArchPair K → ℝ)
    (hTest : ∀ X Z, 0 < X → ∀ (t : Data 50 K), (∀ v (u : Fin 50 → LocalField v), beta q v • u = twist t v u) →
      ∀ (p : Pair K) (z : GlobalTwistedVectors (twist t)),
      quarticShellSlice (chosenContent c) Z (archPairOf p) →
      contentIdeal p = ((chosenContent c).val : NFFractionalIdeal K) →
      (invFive hD N₀ z.val 0 = p.val.1 ∧ invFive hD N₀ z.val 1 = p.val.2) →
      f X (labels (pfaffianScaledDiscriminantData hD) k (globalRecord t z)
        (S ∪ (pfaffianScaledDiscriminantData hD).activePrimes S (globalRecord t z))) (archPairOf p) = 1 →
      p ∈ tested hC U c X Z)
    (u : 𝓞 K) (hu : (u:K) ≠ 0) (A : ℝ) (hA₀ : 0 ≤ A)
    (huS : ∀ v ∈ S, 1 ≤ coeffOrder v (u:K))
    (hc : ∀ y, integralFive q y → ∃ z : Fin 50 → 𝓞 K, ∀ i, (z i:K) = (u:K)*y i)
    (hO : ∀ (p : Pair K) (P : (Fin 50 → K) → Prop) (Z L : ℝ), 0 < Z → 0 ≤ L →
      (∀ x, P x → integralFive q x ∧ invFive hD N₀ x 0 = p.val.1 ∧ invFive hD N₀ x 1 = p.val.2) →
      (∀ x, P x → ∀ z : Fin 50 → 𝓞 K, (∀ j, (z j:K) = (u:K)*x j) →
        orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K ((pfaffianScaledDiscriminantData hD).eval z))) ≤ Z ∧
        (((pfaffianScaledDiscriminantData hD).badIdeal z).val.absNorm:ℝ) ≤ L) →
      Finite (modelOrbits (rationalFive q) P) ∧ (Nat.card (modelOrbits (rationalFive q) P):ℝ) ≤
        A * L^d * Z^η) :
    ∃ C Z₀ : ℝ, 0 ≤ C ∧ 2 ≤ Z₀ ∧ ∀ X Z : ℝ, 0 < X → Z₀ ≤ Z →
        ∀ (x : Retained hC 5 U c S b X Z → Fin 50 → K),
          (∀ i, ∃ t : GroupFive (AlgebraicClosure K), Transporter (actualTranslationFive (shortCurve i.1.val))
            (retainedCocycle 5 hC U c S b X Z i) (x i) t) →
        ∀ t : Data 50 K, (∀ v (u : Fin 50 → LocalField v), beta q v • u = twist t v u) →
        ∀ P : Finset (GlobalTwistedVectors (twist t)),
        let A := fun (g : PfaffianWeilBeta.Arch K) (j : LayerFive K) l => windowFive (h c Z) g (pivotFive K)
          (cutDomain (chosenContent c) Z (f X) (some l)) j
        let B := fun (g : PfaffianWeilBeta.Arch K) (j : LayerFive K) => windowFive (h c Z) g (pivotFive K)
          (cutDomain (chosenContent c) Z (f X) none) j
        ∃ E : PfaffianWeilBeta.Arch K → ℝ≥0∞,
          (∀ g ∈ F ∩ bodyCoreFive D Z ε q,
            ENNReal.ofReal (badCount (n:=49) (e:=60) (R:=GroupFive K) (pfaffianScaledDiscriminantData hD) S k t
              (fun v => localFive v hD N₀ (chosenContent c)) (fun _ : LayerFive K => ((5^Module.finrank ℚ K:ℕ):ℝ)⁻¹) (A g) (B g)
              (Z^b) x P) ≤ E g) ∧
          (∫⁻ g in F ∩ bodyCoreFive D Z ε q,E g ∂gauge K) ≤ ENNReal.ofReal (C*Z^(badExponent 60 (Module.finrank ℚ K) b β))
 := by
  have h6 : ∀ v : FinitePrime K, v ∉ (pfaffianScaledDiscriminantData hD).exceptionalPlaces K → (6:𝓞 K) ∉ v.asIdeal :=
    fun v hv h₆ => hv ((pfaffianDiscriminantData hD).scale_exceptional_wild 68024448 (by decide) (by decide) v h₆)
  obtain ⟨B,M,Z₀,hB,hM,hZ₀,he⟩ := bad_pairs (pfaffianActualInvariantPair hD N₀) hC U c S h6 hBW hA hSt hP hS
    5 (torsion_pairs_five hC c) (clearingFiveUnit u hu ^ 2) hb
  obtain ⟨R,hR,hr'⟩ := bad_body_box_five (k:=k) (ε:=ε) D h H hH hr q u
  obtain ⟨L,N,Y,hL,hN,hY,hboxes⟩ := bad_boxes_five hInv hD hb R hR
  let := gauge_haar hW
  have hw : gauge K (pivotFive K)⁻¹ ≠ ⊤ := by
    rw [gauge_inv hW]
    exact pivot_five.1.measure_lt_top.ne
  obtain ⟨C,hC₀,hbound⟩ := bad_average_power (by decide) (Module.finrank_pos (R:=ℚ) (M:=K))
    hb L N B M A hL hN hB hM hA₀ (gauge K F) ((5^Module.finrank ℚ K:ℕ):ℝ≥0∞)
    (gauge K (pivotFive K)⁻¹) hfin (ENNReal.natCast_ne_top _) hw
  let a := 2 * ∑ _j : LayerFive K, ((5^Module.finrank ℚ K:ℕ):ℝ)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  let D₀ := a * (Fintype.card (LayerFive K):ℝ)
  refine ⟨D₀*C,max Z₀ Y,by unfold D₀; positivity,hZ₀.trans (le_max_left _ _),?_⟩
  intro X Z hX hZ x ht t ht' P A' B'
  have hz : 1 ≤ Z := by linarith [hZ₀.trans ((le_max_left _ _).trans hZ)]
  have hz' := zero_lt_one.trans_le hz
  obtain ⟨T,hT,hT'⟩ := he X Z ((le_max_left _ _).trans hZ)
  let T' := T.filter fun p => quarticShellSlice (chosenContent c) Z (archPairOf p)
  have hT₀ : (T'.card:ℝ) ≤ M*Z^(5/6-b/104) :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hT
  have horbit := bad_pairs_five hD N₀ (β:=β) c q u hu A hO Z B hz' hB T
    (fun p y hd hp hs => (hT' p y hd hp hs).1)
  obtain ⟨hE,hN'⟩ := hboxes Z ((le_max_right _ _).trans hZ)
  obtain ⟨v,hv,hcard,hint⟩ := bad_count_five hInv hD N₀ hHo hC U c S b X Z hW D ε k hLow
    (fun _ ht => hS (Finset.mem_union_left _ ht)) (fun _ ht => hS (Finset.mem_union_right _ ht))
    q t ht' u hu huS hc x ht (f X) (hTest X Z hX t ht') F hF (h c Z) (Z^β)
    (R*Z^(boxExponent 60 (Module.finrank ℚ K) ε)) (A*(Z^β)^d*(B*Z)^η) T'
    (fun p y hd hp hs hl he => Finset.mem_filter.mpr ⟨(hT' p y hd hp hs).2 hl he,hs⟩)
    horbit (hr' c Z hz hb.window.eps_pos.le (f X)) P hE
  refine ⟨fun g => ENNReal.ofReal a * v g,fun g hg => ?_,?_⟩
  · unfold badCount
    rw [ENNReal.ofReal_mul ha,ENNReal.ofReal_natCast]
    exact mul_le_mul_right (hcard g hg) _
  rw [lintegral_const_mul _ hv,show D₀*C*Z^(badExponent 60 (Module.finrank ℚ K) b β) =
      a*((Fintype.card (LayerFive K):ℝ)*(C*Z^(badExponent 60 (Module.finrank ℚ K) b β))) by unfold D₀; ring,
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact mul_le_mul_right (hint.trans (mul_le_mul_right (hbound Z hz _ _ hN' hT₀) _)) _

end SelmerRank.HigherRecord
