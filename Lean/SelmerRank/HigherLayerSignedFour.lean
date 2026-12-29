import SelmerRank.HigherLayerFinite
import SelmerRank.HigherRetainedHTFour

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal Topology
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant WeilPairAdmissible QuarticPoint
open HigherLocalModels CubicWeilUnfold HigherWeilLattice QuarticArchChart
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFour.finite
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour
variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K))


theorem signed_data_four
    (hW : WeilPGL2Input K)
    (L : ℝ → ℝ → ℝ) (k : ℕ)
    (f : ClassGroup (𝓞 K) → ℝ → Labels K 20 k → ArchPair K → ℝ)
    (b : ℝ)
    (hsel : ∀ c X Z, 0 < X → SelectedFour hC U c (T c) b X Z k (cut k (invFour) (f c X)))
    (htest : JointShellEquality (D:=quadricDeltaStarData) T (fun a v => localFour v a) QuadricWeilCalibration.sectionJacobian 4 k f L)
    (hmodels : RetainedWithTransportFour hC U T b) :
    ∃ (H : ℝ) (h : ClassGroup (𝓞 K) → ℝ → BranchFour K → QuadricWeilBeta.Arch K),
      0 < H ∧ (∀ c Z, 0 < Z → ∀ s p, quarticShellSlice (chosenContent c) Z p →
        mixedPair p ∈ tupleBase s.1 → ∀ v i,
          ‖(h c Z s • sectionAt (sectionsFour s.1 s.2) p) v i‖ ≤ H * height K (Real.log Z/24)) ∧ ∃ m n : ℕ, ∃ F : (((Fin m → ℝ) × (Index 20 K → ℝ)) × (Fin n → ℝ)) → Prop,
      RealExpRegion _ F ∧ ∃ p : ParamsFour K k → LayerFour K → Fin m → ℝ, ∃ empty, region F empty = ∅ ∧
      (∀ z j, region F (p z j) = windowFour (h z.1 z.2.2.1) z.2.2.2.1 (pivotFour K)
        (parameterDomain f z) j) ∧
      ∀ c X Z, 0 < X → 2 ≤ Z →
      let I := Retained hC 4 U c (T c) b X Z
      ∃ (x : I → Fin 20 → K) (r : I → Vectors K 20) (u : I → QuadricWeilBeta.Arch K),
        (∀ i, u i • r i = embed (x i)) ∧
        (∀ i, ∃ t : GroupFour (AlgebraicClosure K), Transporter (actualTranslationFour (shortCurve i.1.val))
          (retainedCocycle 4 hC U c (T c) b X Z i) (x i) t) ∧
        (∀ i, invFour (x i) 0 = i.1.val.val.1 ∧ invFour (x i) 1 = i.1.val.val.2) ∧
        (∀ i v, solubleFour (model (x i) v)) ∧
        (∀ i v, ∃ g : GroupFour (LocalField v), localVectorIntegral v (g • model (x i) v)) ∧
        (∀ i, exactFour (x i)) ∧
        (∀ i j, x i ∈ MulAction.orbit (GroupFour K) (x j) → i = j) ∧
        (∀ i, Finite (stabilizer (QuadricWeilBeta.Arch K) (r i))) ∧
        (∀ i, Nat.card (stabilizer (GroupFour K) (x i)) = 1) ∧
        (∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/24)) ∧
        ∀ q g,
        let p₀ := fun j => p (c,X,Z,g,none) j
        let p₁ := fun j l => p (c,X,Z,g,some l) j
        (∀ j l, region F (p₁ j l) ⊆ region F (p₀ j)) ∧
        (∀ j y, y ∈ region F (p₀ j) → ∃ z ∈ pivotFour K, ∃ v : Vectors K 20,
          (∀ v' i, ‖v v' i‖ ≤ H * height K (Real.log Z/24)) ∧
          y = vectorCoords (action actFour g (action actFour z v))) ∧
        (∀ y : Fin 20 → K, ∀ j, embedding y ∈ region F (p₀ j) →
          ∃ l : Pair K, invFour y 0 = l.val.1 ∧ invFour y 1 = l.val.2) ∧
        (∀ i, ∀ y : Fin 20 → K, y ∈ MulAction.orbit (GroupFour K) (x i) →
          weightOf (r i) (embed y) g (pivotFour K) = ∑ j, if embedding y ∈ region F (p₀ j) then
            ENNReal.ofReal ((branchCount j.1.1:ℝ)⁻¹) else 0) ∧
        (∀ i, ∀ y : Fin 20 → K, y ∈ MulAction.orbit (GroupFour K) (x i) →
          ∀ z : AdelicVectors K 20, (∀ v, (LocalIntegers v).subtype ∘ z v = beta q v • model y v) →
          ∀ j, embedding y ∈ region F (p₀ j) →
          embedding y ∈ region F (p₁ j (labels quadricDeltaStarData k z (T c ∪ quadricDeltaStarData.activePrimes (T c) z)))) ∧
        windowIntegral (T c) (fun j : LayerFour K => (branchCount j.1.1:ℝ)⁻¹) k F quadricDeltaStarData
          (fun v => localFour v (chosenContent c)) p₁ =
            (gauge K (pivotFour K)).toReal * ((localFactor K 4 / scalar K ^ 18).toReal * L X Z) := by
  obtain ⟨H,hH,h,hr⟩ := common_four_radius (K:=K)
  obtain ⟨m,n,F,hF,p,he,hV⟩ := parameter_exact_four hW h f (parameter_region (G:=QuadricWeilBeta.Arch K) f htest.1.1)
  let a := fun j : LayerFour K => (branchCount j.1.1:ℝ)⁻¹
  have ha : ∀ j, 0 ≤ a j := fun _ => by unfold a; positivity
  let z : ParamsFour K k := (1,0,0,1,none)
  let σ : ArchSectionLabels K := fun _ => true
  let j : LayerFour K := ⟨⟨σ,fun _ => ⟨false,by simp [archLabelAllowed]⟩⟩,⟨0,branch_pos σ⟩⟩
  refine ⟨H,h,hH,hr,m,n,F,hF,p,p z j,?_,he,fun c X Z hX hZ => ?_⟩
  · rw [he]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨q,hq,_⟩
    have ht : quarticShellSlice (chosenContent 1) 0 q := hq.1
    obtain ⟨_,hl,hu⟩ := (quarticShellSlice_iff _ _ _).mp ht
    linarith
  have hz : 0 < Z := lt_of_lt_of_le (by norm_num) hZ
  obtain ⟨x,ht,hx,hsol,hl,hex,hd,hrat,hm⟩ := hmodels c X Z hX hZ
  let I := Retained hC 4 U c (T c) b X Z
  choose s hσ hc u hu using hm
  let r := fun i : I => h c Z (s i) • sectionAt (sectionsFour (s i).1 (s i).2) (archPairOf i.1.val)
  have hcard (i : I) : branchCount (s i).1 ≤ Nat.card (stabilizer (QuadricWeilBeta.Arch K) (r i)) := by
    rw [section_stabilizer]
    exact hc i
  have hsample (i : I) := (retained_sample hC c X Z 4 U (T c) b i).1
  refine ⟨x,r,fun i => u i * (h c Z (s i))⁻¹,fun i => by rw [mul_smul,inv_smul_smul]; exact hu i,
    ht,hx,hsol,hl,hex,hd,fun i => Nat.finite_of_card_ne_zero (Nat.ne_of_gt
      (lt_of_lt_of_le (branch_pos _) (hcard i))),hrat,
    fun i => hr c Z hz (s i) _ (hsample i) (hσ i),fun q g => ?_⟩
  let B := {z | quarticShellSlice (chosenContent c) Z z}
  let p₀ := fun j => p (c,X,Z,g,none) j
  let p₁ := fun j l => p (c,X,Z,g,some l) j
  have h₀ (j) : region F (p₀ j) = windowFour (h c Z) g (pivotFour K) B j := he _ _
  have h₁ (j l) : region F (p₁ j l) =
      windowFour (h c Z) g (pivotFour K) {z ∈ B | f c X l z = 1} j := he _ _
  have hreg : ∀ z ∈ B, archRegular z := fun _ hz => hz.1.1
  refine ⟨fun j l => ?_,fun j y hy => ?_,fun y j hy => ?_,fun i y hy => ?_,
    fun i y hy z hz' j hj => ?_,?_⟩
  · rw [h₀,h₁]
    exact window_mono (sectionsFour j.1.1 j.1.2) (h c Z j.1) g _ _ (fun _ hz => ⟨hz.1.1,hz.2⟩)
  · rw [h₀] at hy
    exact layer_box_four _ _ _ _ _ (fun s z hz => hr c Z (by positivity) s z hz.1 hz.2) j y hy
  · rw [h₀] at hy
    exact (window_test_four _ _ _ _ hreg j y hy k (f c X)).1
  · simp_rw [he]
    obtain ⟨w,rfl⟩ := hy
    refine layer_weight_four_exact _ _ _ B (s i) _ ⟨hsample i,hσ i⟩ _ ⟨WeilBeta.arch (QuadricWeilAdeles.δGroup K) w * u i,?_⟩
    rw [mul_smul,hu]
    exact embed_smulFour w (x i)
  · rw [h₀] at hj
    rw [h₁]
    exact (window_test_four _ _ _ _ hreg j y hj k (f c X)).2 _
      (selected_translate_four hC U c (T c) b X Z k _ (hsel c X Z hX) i _ (hx i) q y hy z hz')
  · refine htest.2 _ a ha m n F _ c X Z hX hz p₁ (by exact 1) (fun j => region F (p₀ j)) ?_ ?_ (fun l => hV (c,X,Z,g,some l))
    · intro j l
      rw [h₀,h₁]
      exact window_mono (sectionsFour j.1.1 j.1.2) (h c Z j.1) g _ _ (fun _ hz => ⟨hz.1.1,hz.2⟩)
    · intro j
      rw [h₀]
      exact layer_finite actFour (fun _ => four_matrix) _ _ pivot_four.1 _
        _ (layer_box_four _ _ _ _ _ (fun s z hz => hr c Z (by positivity) s z hz.1 hz.2) j)

end SelmerRank.HigherRecord
