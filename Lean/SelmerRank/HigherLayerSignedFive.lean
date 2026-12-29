import SelmerRank.HigherLayerFinite
import SelmerRank.HigherRetainedHTFive

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 500000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal Topology
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant WeilPairAdmissible QuarticPoint
open HigherLocalModels CubicWeilUnfold HigherWeilLattice QuarticArchChart
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticArchChart.completionCharZero QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFive.finite
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 5000] archActionFive
variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K))


theorem signed_data_five (Pred : (Fin 50 → K) → Prop)
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit)
    (hW : WeilPGL2Input K)
    (L : ℝ → ℝ → ℝ) (k : ℕ)
    (f : ClassGroup (𝓞 K) → ℝ → Labels K 50 k → ArchPair K → ℝ)
    (b : ℝ)
    (hsel : ∀ c X Z, 0 < X → SelectedFive hC U c (T c) b X Z k hD N₀ (cut k (invFive hD N₀) (f c X)))
    (htest : JointShellEquality (D:=(pfaffianScaledDiscriminantData hD)) T (fun a v => localFive v hD N₀ a) PfaffianWeilSection.sectionJacobian 5 k f L)
    (hmodels : RetainedWithTransportFiveFor hC U T hD N₀ Pred b) :
    ∃ (H : ℝ) (h : ClassGroup (𝓞 K) → ℝ → PfaffianWeilBeta.Arch K),
      0 < H ∧ (∀ c Z, 0 < Z → ∀ p, quarticShellSlice (chosenContent c) Z p →
        ∀ v i, ‖(h c Z • sectionAt (sectionsFive K) p) v i‖ ≤ H * height K (Real.log Z/60)) ∧ ∃ m n : ℕ, ∃ F : (((Fin m → ℝ) × (Index 50 K → ℝ)) × (Fin n → ℝ)) → Prop,
      RealExpRegion _ F ∧ ∃ p : ParamsFive K k → LayerFive K → Fin m → ℝ, ∃ empty, region F empty = ∅ ∧
      (∀ z j, region F (p z j) = windowFive (h z.1 z.2.2.1) z.2.2.2.1 (pivotFive K)
        (parameterDomain f z) j) ∧
      ∀ c X Z, 0 < X → 2 ≤ Z →
      let I := Retained hC 5 U c (T c) b X Z
      ∃ (x : I → Fin 50 → K) (r : I → Vectors K 50) (u : I → PfaffianWeilBeta.Arch K),
        (∀ i, u i • r i = embed (x i)) ∧
        (∀ i, ∃ t : GroupFive (AlgebraicClosure K), Transporter (actualTranslationFive (shortCurve i.1.val))
          (retainedCocycle 5 hC U c (T c) b X Z i) (x i) t) ∧
        (∀ i, invFive hD N₀ (x i) 0 = i.1.val.val.1 ∧ invFive hD N₀ (x i) 1 = i.1.val.val.2) ∧
        (∀ i v, solubleFive (model (x i) v)) ∧
        (∀ i v, ∃ g : GroupFive (LocalField v), localVectorIntegral v (g • model (x i) v)) ∧
        (∀ i, OrbitFive Pred (x i)) ∧
        (∀ i j, x i ∈ MulAction.orbit (GroupFive K) (x j) → i = j) ∧
        (∀ i, Finite (stabilizer (PfaffianWeilBeta.Arch K) (r i))) ∧
        (∀ i, Nat.card (stabilizer (GroupFive K) (x i)) = 1) ∧
        (∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/60)) ∧
        ∀ q g,
        let p₀ := fun j => p (c,X,Z,g,none) j
        let p₁ := fun j l => p (c,X,Z,g,some l) j
        (∀ j l, region F (p₁ j l) ⊆ region F (p₀ j)) ∧
        (∀ j y, y ∈ region F (p₀ j) → ∃ z ∈ pivotFive K, ∃ v : Vectors K 50,
          (∀ v' i, ‖v v' i‖ ≤ H * height K (Real.log Z/60)) ∧
          y = vectorCoords (action actFive g (action actFive z v))) ∧
        (∀ y : Fin 50 → K, ∀ j, embedding y ∈ region F (p₀ j) →
          ∃ l : Pair K, invFive hD N₀ y 0 = l.val.1 ∧ invFive hD N₀ y 1 = l.val.2) ∧
        (∀ i, ∀ y : Fin 50 → K, y ∈ MulAction.orbit (GroupFive K) (x i) →
          weightOf (r i) (embed y) g (pivotFive K) = ∑ j, if embedding y ∈ region F (p₀ j) then
            ENNReal.ofReal (((5^Module.finrank ℚ K:ℕ):ℝ)⁻¹) else 0) ∧
        (∀ i, ∀ y : Fin 50 → K, y ∈ MulAction.orbit (GroupFive K) (x i) →
          ∀ z : AdelicVectors K 50, (∀ v, (LocalIntegers v).subtype ∘ z v = beta q v • model y v) →
          ∀ j, embedding y ∈ region F (p₀ j) →
          embedding y ∈ region F (p₁ j (labels (pfaffianScaledDiscriminantData hD) k z (T c ∪ (pfaffianScaledDiscriminantData hD).activePrimes (T c) z)))) ∧
        windowIntegral (T c) (fun _ : LayerFive K => ((5^Module.finrank ℚ K:ℕ):ℝ)⁻¹) k F (pfaffianScaledDiscriminantData hD)
          (fun v => localFive v hD N₀ (chosenContent c)) p₁ =
            (gauge K (pivotFive K)).toReal * ((localFactor K 5 / scalar K ^ 48).toReal * L X Z) := by
  obtain ⟨H,hH,h,hr⟩ := common_five_radius (K:=K)
  obtain ⟨m,n,F,hF,p,he,hV⟩ := parameter_exact_five hW hInv hD N₀ hB h f (parameter_region (G:=PfaffianWeilBeta.Arch K) f htest.1.1)
  let a := fun _ : LayerFive K => ((5^Module.finrank ℚ K:ℕ):ℝ)⁻¹
  have ha : ∀ j, 0 ≤ a j := fun _ => by unfold a; positivity
  let z : ParamsFive K k := (1,0,0,1,none)
  let j : LayerFive K := ⟨0,by positivity⟩
  refine ⟨H,h,hH,hr,m,n,F,hF,p,p z j,?_,he,fun c X Z hX hZ => ?_⟩
  · rw [he]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨q,hq,_⟩
    have ht : quarticShellSlice (chosenContent 1) 0 q := hq
    obtain ⟨_,hl,hu⟩ := (quarticShellSlice_iff _ _ _).mp ht
    linarith
  have hz : 0 < Z := lt_of_lt_of_le (by norm_num) hZ
  obtain ⟨x,ht,hx,hsol,hl,hex,hd,hrat,hm⟩ := hmodels c X Z hX hZ
  let I := Retained hC 5 U c (T c) b X Z
  choose hc u hu using hm
  let r := fun i : I => h c Z • sectionAt (sectionsFive K) (archPairOf i.1.val)
  have hcard (i : I) : 5^Module.finrank ℚ K ≤ Nat.card (stabilizer (PfaffianWeilBeta.Arch K) (r i)) := by
    rw [section_stabilizer]
    exact hc i
  have hsample (i : I) := (retained_sample hC c X Z 5 U (T c) b i).1
  refine ⟨x,r,fun i => u i * (h c Z)⁻¹,fun i => by rw [mul_smul,inv_smul_smul]; exact hu i,
    ht,hx,hsol,hl,hex,hd,fun i => Nat.finite_of_card_ne_zero (Nat.ne_of_gt
      (lt_of_lt_of_le (by positivity) (hcard i))),hrat,
    fun i => hr c Z hz _ (hsample i),fun q g => ?_⟩
  let B := {z | quarticShellSlice (chosenContent c) Z z}
  let p₀ := fun j => p (c,X,Z,g,none) j
  let p₁ := fun j l => p (c,X,Z,g,some l) j
  have h₀ (j) : region F (p₀ j) = windowFive (h c Z) g (pivotFive K) B j := he _ _
  have h₁ (j l) : region F (p₁ j l) =
      windowFive (h c Z) g (pivotFive K) {z ∈ B | f c X l z = 1} j := he _ _
  have hreg : ∀ z ∈ B, archRegular z := fun _ hz => hz.1.1
  refine ⟨fun j l => ?_,fun j y hy => ?_,fun y j hy => ?_,fun i y hy => ?_,
    fun i y hy z hz' j hj => ?_,?_⟩
  · rw [h₀,h₁]
    exact window_mono (sectionsFive K) (h c Z) g _ _ (fun _ hz => hz.1)
  · rw [h₀] at hy
    exact layer_box_five _ _ _ _ _ (hr c Z hz) j y hy
  · rw [h₀] at hy
    exact (window_test_five hInv hD N₀ _ _ _ _ hreg j y hy k (f c X)).1
  · simp_rw [he]
    obtain ⟨w,rfl⟩ := hy
    refine layer_weight_five_exact hInv hD N₀ hB _ _ _ B _ (hsample i) (hsample i).1.1 _ ⟨WeilBeta.arch (PfaffianWeilAdeles.δGroup K) w * u i,?_⟩
    rw [mul_smul,hu]
    exact embed_smulFive w (x i)
  · rw [h₀] at hj
    rw [h₁]
    exact (window_test_five hInv hD N₀ _ _ _ _ hreg j y hj k (f c X)).2 _
      (selected_translate_five hC U c (T c) b X Z k hInv hD N₀ _ (hsel c X Z hX) i _ (hx i) q y hy z hz')
  · refine htest.2 _ a ha m n F _ c X Z hX hz p₁ (by exact 1) (fun j => region F (p₀ j)) ?_ ?_ (fun l => hV (c,X,Z,g,some l))
    · intro j l
      rw [h₀,h₁]
      exact window_mono (sectionsFive K) (h c Z) g _ _ (fun _ hz => hz.1)
    · intro j
      rw [h₀]
      exact layer_finite actFive (fun _ => five_matrix) _ _ pivot_five.1 _
        _ (layer_box_five _ _ _ _ _ (hr c Z hz) j)

end SelmerRank.HigherRecord

