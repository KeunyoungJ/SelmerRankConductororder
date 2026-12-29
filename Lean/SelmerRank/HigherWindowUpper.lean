import SelmerRank.HigherWindowTests
import SelmerRank.HigherLocalPrecision

/-! A uniform graph and one upper estimate for the active integral
suffice for the raw upper on all dyadic shells. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal Topology
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant WeilPairAdmissible QuarticPoint
open HigherLocalModels CubicWeilUnfold HigherWeilLattice
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
attribute [local instance] CoverFour.finite CoverFive.finite
variable {K : Type} [Field K] [NumberField K] {J : Type} [Fintype J]
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K))
    (hW : WeilPGL2Input K)
    (hU : ∀ X E, U X E = 0 ∨ U X E = 1)
    (hA : OpenAITheoremAForFixedExtension K)
    (hS : ∀ c, wildPlaces K ∪ contentSupport (chosenContent c) ⊆ T c)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (L : ℝ → ℝ → ℝ) (hL : PairEstimate hC U L)
    (H : ℝ) (hH : 0 < H)
    (hBW : BarroeroWidmerProjectionInput)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (k : ℕ) (hk : 0 < k)
    {P V : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
attribute [local instance 2000] archActionFour
variable [Fintype (Class K)] (D : ∀ q : Class K, CoverFour q)
    (W : Set (QuadricWeilBeta.Arch K)) (hw : IsCompact W)
    (hw₀ : W ∈ 𝓝 (1 : QuadricWeilBeta.Arch K))
    (F : (P × (Index 20 K → ℝ)) × V → Prop) (hF : RealExpRegion _ F)
    (f : ClassGroup (𝓞 K) → ℝ → Labels K 20 k → (Fin 20 → K) → ℝ)
    (b ε s : ℝ) (hs : WindowPowers 20 24 (Module.finrank ℚ K) k b ε s)

include hW hU hA hS hred hI hf hL hH hBW ha hk hw hw₀ hF hs in
theorem window_upper_four
    (hp : ∀ c : ClassGroup (𝓞 K), WindowPrecision quadricDeltaStarData (fun v => localFour v (chosenContent c)) k)
    (hsel : ∀ c X Z, 0 < X → SelectedFour hC U c (T c) b X Z k (f c X))
    (hfamily : ∀ c X Z, 0 < X → 2 ≤ Z →
      let I := Retained hC 4 U c (T c) b X Z
      ∃ (x : I → Fin 20 → K) (r : I → Vectors K 20) (u : I → QuadricWeilBeta.Arch K),
        (∀ i, u i • r i = embed (x i)) ∧
        (∀ i, invFour (x i) 0 = i.1.val.val.1 ∧ invFour (x i) 1 = i.1.val.val.2) ∧
        (∀ i v, solubleFour (model (x i) v)) ∧
        (∀ i v, ∃ g : GroupFour (LocalField v), localVectorIntegral v (g • model (x i) v)) ∧
        (∀ i, exactFour (x i)) ∧
        (∀ i j, x i ∈ MulAction.orbit (GroupFour K) (x j) → i = j) ∧
        (∀ i, Finite (stabilizer (QuadricWeilBeta.Arch K) (r i))) ∧
        (∀ i, Nat.card (stabilizer (GroupFour K) (x i)) = 1) ∧
        (∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/24)) ∧
        ∀ q g, g ∈ bodyCoreFour D Z ε q →
        ∃ (p : J → Labels K 20 k → P) (d : J → P),
          (∀ j l, region F (p j l) ⊆ region F (d j)) ∧
          (∀ j y, y ∈ region F (d j) → ∃ z ∈ W, ∃ v : Vectors K 20,
            (∀ v' i, ‖v v' i‖ ≤ H * height K (Real.log Z/24)) ∧
            y = vectorCoords (action actFour g (action actFour z v))) ∧
          (∀ y : Fin 20 → K, ∀ j, embedding y ∈ region F (d j) →
            ∃ l : Pair K, invFour y 0 = l.val.1 ∧ invFour y 1 = l.val.2) ∧
          (∀ i, ∀ y : Fin 20 → K, y ∈ MulAction.orbit (GroupFour K) (x i) →
            weightOf (r i) (embed y) g W ≤ ∑ j, if embedding y ∈ region F (d j) then ENNReal.ofReal (a j) else 0) ∧
          (∀ y : Fin 20 → K, ∀ j l, embedding y ∈ region F (d j) → f c X l y = 1 →
            embedding y ∈ region F (p j l)) ∧
          windowIntegral (T c) a k F quadricDeltaStarData (fun v => localFour v (chosenContent c)) p ≤
            (gauge K W).toReal * ((localFactor K 4 / scalar K ^ 18).toReal * |L X Z|)) :
    OneSidedRank.RawUpper hC 4 U := by
  let := gauge_haar hW
  have hV := (Measure.measure_pos_of_mem_nhds (gauge K) hw₀).ne'
  have hfin := (hw.measure_lt_top (μ:=gauge K)).ne
  have h (c : ClassGroup (𝓞 K)) (q : Class K) := beta_upper_four hC U c (T c) b ε s
    (fun v hv => hS c (Finset.mem_union_left _ hv)) a ha hBW k hk H hH _ hfin hV D W hw q F hF hs
    (fun j => hp c (T c) j)
  choose Y B hY hB hu using h
  obtain ⟨Z₀,hZ₀,hz⟩ := common_threshold (fun i : ClassGroup (𝓞 K) × Class K => fun Z => Y i.1 i.2 ≤ Z)
    (fun i => ⟨_,hY i.1 i.2,fun Z hz => hz⟩)
  refine pointwiseFour hC U T b hW hU hA hS hred hI C hf hs.positive hs.small _
    (pairEstimate_abs hC U hU L hL) H ε hH hs.eps_pos hs.eps_small D W hw hw₀ Z₀
    hZ₀ s hs.exponent_pos hs.exponent_small B hB (fun c X Z _ hZ q => ?_) (fun c X Z hX hZ => ?_)
  · have hZ' : 0 < Z := lt_of_lt_of_le (by norm_num) (hZ₀.trans hZ)
    exact add_nonneg (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
      (mul_nonneg (hB c q) (by positivity))
  · obtain ⟨x,r,u,hu',hx,hsol,hl,he,hd,hst,hrat,hr,hwin⟩ := hfamily c X Z hX (hZ₀.trans hZ)
    refine ⟨x,r,u,hu',fun i => discr_four _ (by rw [regular,(hx i).1,(hx i).2]; exact i.1.val.property),
      hl,he,hd,hst,hrat,hr,fun q g hg => ?_⟩
    obtain ⟨p,d,hsub,hbox,hreg,harch,ht,hmain⟩ := hwin q g hg
    exact hu c q X Z (hz (c,q) Z hZ) x r g hg hx hsol hd hr p d hsub hbox hreg harch
      (fun i y hy z hz' j hj => ht y j _ hj (selected_translate_four hC U c (T c) b X Z k _
        (hsel c X Z hX) i (x i) (hx i) q y hy z hz')) _ hmain

end Four
section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive
variable [Fintype (Class K)]
    (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (D : ∀ q : Class K, CoverFive q)
    (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W)
    (hw₀ : W ∈ 𝓝 (1 : PfaffianWeilBeta.Arch K))
    (F : (P × (Index 50 K → ℝ)) × V → Prop) (hF : RealExpRegion _ F)
    (f : ClassGroup (𝓞 K) → ℝ → Labels K 50 k → (Fin 50 → K) → ℝ)
    (b ε s : ℝ) (hs : WindowPowers 50 60 (Module.finrank ℚ K) k b ε s)

include hInv hW hU hA hS hred hI hf hL hH hBW ha hk hw hw₀ hF hs in
theorem window_upper_five
    (hp : ∀ c : ClassGroup (𝓞 K), WindowPrecision (pfaffianScaledDiscriminantData hD) (fun v => localFive v hD N₀ (chosenContent c)) k)
    (hsel : ∀ c X Z, 0 < X → SelectedFive hC U c (T c) b X Z k hD N₀ (f c X))
    (hfamily : ∀ c X Z, 0 < X → 2 ≤ Z →
      let I := Retained hC 5 U c (T c) b X Z
      ∃ (x : I → Fin 50 → K) (r : I → Vectors K 50) (u : I → PfaffianWeilBeta.Arch K),
        (∀ i, u i • r i = embed (x i)) ∧
        (∀ i, invFive hD N₀ (x i) 0 = i.1.val.val.1 ∧ invFive hD N₀ (x i) 1 = i.1.val.val.2) ∧
        (∀ i v, solubleFive (model (x i) v)) ∧
        (∀ i v, ∃ g : GroupFive (LocalField v), localVectorIntegral v (g • model (x i) v)) ∧
        (∀ i, exactFive (x i)) ∧
        (∀ i j, x i ∈ MulAction.orbit (GroupFive K) (x j) → i = j) ∧
        (∀ i, Finite (stabilizer (PfaffianWeilBeta.Arch K) (r i))) ∧
        (∀ i, Nat.card (stabilizer (GroupFive K) (x i)) = 1) ∧
        (∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/60)) ∧
        ∀ q g, g ∈ bodyCoreFive D Z ε q →
        ∃ (p : J → Labels K 50 k → P) (d : J → P),
          (∀ j l, region F (p j l) ⊆ region F (d j)) ∧
          (∀ j y, y ∈ region F (d j) → ∃ z ∈ W, ∃ v : Vectors K 50,
            (∀ v' i, ‖v v' i‖ ≤ H * height K (Real.log Z/60)) ∧
            y = vectorCoords (action actFive g (action actFive z v))) ∧
          (∀ y : Fin 50 → K, ∀ j, embedding y ∈ region F (d j) →
            ∃ l : Pair K, invFive hD N₀ y 0 = l.val.1 ∧ invFive hD N₀ y 1 = l.val.2) ∧
          (∀ i, ∀ y : Fin 50 → K, y ∈ MulAction.orbit (GroupFive K) (x i) →
            weightOf (r i) (embed y) g W ≤ ∑ j, if embedding y ∈ region F (d j) then ENNReal.ofReal (a j) else 0) ∧
          (∀ y : Fin 50 → K, ∀ j l, embedding y ∈ region F (d j) → f c X l y = 1 →
            embedding y ∈ region F (p j l)) ∧
          windowIntegral (T c) a k F (pfaffianScaledDiscriminantData hD) (fun v => localFive v hD N₀ (chosenContent c)) p ≤
            (gauge K W).toReal * ((localFactor K 5 / scalar K ^ 48).toReal * |L X Z|)) :
    OneSidedRank.RawUpper hC 5 U := by
  let := gauge_haar hW
  have hV := (Measure.measure_pos_of_mem_nhds (gauge K) hw₀).ne'
  have hfin := (hw.measure_lt_top (μ:=gauge K)).ne
  have h (c : ClassGroup (𝓞 K)) (q : Class K) := beta_upper_five hC U c (T c) b ε s
    (fun v hv => hS c (Finset.mem_union_left _ hv)) a ha hBW k hk H hH _ hfin hV hInv hD N₀ D W hw q F hF hs
    (fun j => hp c (T c) j)
  choose Y B hY hB hu using h
  obtain ⟨Z₀,hZ₀,hz⟩ := common_threshold (fun i : ClassGroup (𝓞 K) × Class K => fun Z => Y i.1 i.2 ≤ Z)
    (fun i => ⟨_,hY i.1 i.2,fun Z hz => hz⟩)
  refine pointwiseFive hC U T b hW hU hA hS hred hI C hf hs.positive hs.small _
    (pairEstimate_abs hC U hU L hL) H ε hH hs.eps_pos hs.eps_small D W hw hw₀ hInv Z₀
    hZ₀ s hs.exponent_pos hs.exponent_small B hB (fun c X Z _ hZ q => ?_) (fun c X Z hX hZ => ?_)
  · have hZ' : 0 < Z := lt_of_lt_of_le (by norm_num) (hZ₀.trans hZ)
    exact add_nonneg (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
      (mul_nonneg (hB c q) (by positivity))
  · obtain ⟨x,r,u,hu',hx,hsol,hl,he,hd,hst,hrat,hr,hwin⟩ := hfamily c X Z hX (hZ₀.trans hZ)
    refine ⟨x,r,u,hu',fun i => discr_five hD N₀ _ (by rw [regular,(hx i).1,(hx i).2]; exact i.1.val.property),
      hl,he,hd,hst,hrat,hr,fun q g hg => ?_⟩
    obtain ⟨p,d,hsub,hbox,hreg,harch,ht,hmain⟩ := hwin q g hg
    exact hu c q X Z (hz (c,q) Z hZ) x r g hg hx hsol hd hr p d hsub hbox hreg harch
      (fun i y hy z hz' j hj => ht y j _ hj (selected_translate_five hC U c (T c) b X Z k hInv hD N₀ _
        (hsel c X Z hX) i (x i) (hx i) q y hy z hz')) _ hmain

end Five

theorem window_precision_four (m : ℕ) :
    ∃ k, 0 < k ∧ m ≤ k ∧
    (∀ c : ClassGroup (𝓞 K), WindowPrecision quadricDeltaStarData
      (fun v => localFour v (chosenContent c)) k) ∧
    ∃ b ε s, WindowPowers 20 24 (Module.finrank ℚ K) k b ε s := by
  obtain ⟨k,hk,hm,hp⟩ := common_precision (K:=K) quadricDeltaStarData
    (fun c v => localFour v (chosenContent c)) (fun c => local_four_precision (chosenContent c)) m
  exact ⟨k,hk,hm,hp,window_powers _ _ _ _ (by decide) (by decide) Module.finrank_pos⟩

theorem window_precision_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (m : ℕ) :
    ∃ k, 0 < k ∧ m ≤ k ∧
    (∀ c : ClassGroup (𝓞 K), WindowPrecision (pfaffianScaledDiscriminantData hD)
      (fun v => localFive v hD N₀ (chosenContent c)) k) ∧
    ∃ b ε s, WindowPowers 50 60 (Module.finrank ℚ K) k b ε s := by
  obtain ⟨k,hk,hm,hp⟩ := common_precision (K:=K) (pfaffianScaledDiscriminantData hD)
    (fun c v => localFive v hD N₀ (chosenContent c))
    (fun c => local_five_precision hInv hD N₀ (chosenContent c)) m
  exact ⟨k,hk,hm,hp,window_powers _ _ _ _ (by decide) (by decide) Module.finrank_pos⟩

end SelmerRank.HigherRecord
