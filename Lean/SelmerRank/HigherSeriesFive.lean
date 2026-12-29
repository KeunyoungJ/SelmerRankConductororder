import SelmerRank.HigherOrbitUpper
import SelmerRank.HigherOrbitWindow
import SelmerRank.HigherOrbitLayer
import SelmerRank.HigherOrbitTests
import SelmerRank.HigherRawActualFive
import SelmerRank.HigherSeriesTail

/-! The level-five one-sided bound with marked series convergence. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField MeasureTheory Set MulAction
open scoped Classical NumberField ENNReal Topology
namespace SelmerRank.HigherSiegel
open QuarticPoint CubicWeilUnfold WeilPairAdmissible
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
attribute [local instance] CoverFour.finite CoverFive.finite
variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K)) (b : ℝ)

variable (hW : WeilPGL2Input K)
    (hU : ∀ X E, U X E = 0 ∨ U X E = 1)
    (hA : MarkedSeriesConvergence K)
    (hS : ∀ c, wildPlaces K ∪ contentSupport (chosenContent c) ⊆ T c)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (hb : 0 < b) (hb' : b ≤ 1)
    (L : ℝ → ℝ → ℝ) (hL : PairEstimate hC U L)
    (H ε : ℝ) (hH : 0 < H) (he : 0 < ε) (he' : ε ≤ 1/10)

section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 5000] archActionFive
variable [Fintype (Class K)]
    (D : ∀ q : Class K, CoverFive q) (W : Set (PfaffianWeilBeta.Arch K)) (hw : IsCompact W)
    (hw₀ : W ∈ 𝓝 (1 : PfaffianWeilBeta.Arch K))

include hW hU hA hS hred hI hf hb hb' hL hH he he' hw hw₀ in
theorem upperFive_for_series (Pred : (Fin 50 → K) → Prop) (hP : ∀ x, Pred x → Good cuspData5 x)
    (hInv : FisherPfaffianRelativeInvariantInput)
    (Z₀ : ℝ) (hZ₀ : 2 ≤ Z₀)
    (Φ : ClassGroup (𝓞 K) → ℝ → ℝ → Class K → PfaffianWeilBeta.Arch K → ℝ≥0∞)
    (hbody : ∀ (F : Class K → Set (PfaffianWeilBeta.Arch K)),
      (∀ q, IsFundamentalDomain (gammaFive q) (F q) (gauge K)) →
      ∀ c, UpperError (fun X Z =>
        normalizedBody (gauge K) W F (bodyCoreFive D Z ε) (Φ c X Z) -
          (localFactor K 5 / scalar K ^ 48).toReal *
          (∑ q, (gauge K (F q ∩ bodyCoreFive D Z ε q)).toReal) * L X Z))
    (hfamily : ∀ c X Z, 0 < X → Z₀ ≤ Z →
      let I := Retained hC 5 U c (T c) b X Z
      ∃ (x : I → Fin 50 → K) (r : I → Vectors K 50) (u : I → PfaffianWeilBeta.Arch K),
        (∀ i, u i • r i = embed (x i)) ∧ (∀ i, pfaffianDiscriminant (x i) ≠ 0) ∧
        (∀ i v, ∃ g : GroupFive (LocalField v), localVectorIntegral v (g • model (x i) v)) ∧
        (∀ i, OrbitFive Pred (x i)) ∧
        (∀ i j, x i ∈ MulAction.orbit (GroupFive K) (x j) → i = j) ∧
        (∀ i, Finite (stabilizer (PfaffianWeilBeta.Arch K) (r i))) ∧
        (∀ i, Nat.card (stabilizer (GroupFive K) (x i)) = 1) ∧
        (∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/60)) ∧
        ∀ q g, g ∈ bodyCoreFive D Z ε q →
          (∑' i, ENNReal.ofReal (localWeight (x i)) * multiplicityFive x r W i q g) ≤ Φ c X Z q g)
    (hfin : ∀ F c X Z, 0 < X → Z₀ ≤ Z →
      (∀ q, IsFundamentalDomain (gammaFive q) (F q) (gauge K)) →
      bodyIntegral (gauge K) F (bodyCoreFive D Z ε) (Φ c X Z) ≠ ⊤) :
    OneSidedRank.RawUpper hC 5 U := by
  obtain ⟨F,E,B,hE,hB,hF,hk,hvol,hcount⟩ := normalizedFive_core_for Pred hP hW hInv D W hw hw₀ H hH
  let a := ((50:ℝ)-ε)/60
  have ha : 0 < a := by dsimp [a]; linarith
  have ha' : a < 5/6 := by dsimp [a]; linarith
  let V := (∑ q, gauge K (F q)).toReal
  have hv : (localFactor K 5 / scalar K ^ 48).toReal * V = 5 := by
    have hh := congrArg ENNReal.toReal (volumesFive hW F hF)
    simpa only [V,ENNReal.toReal_mul,ENNReal.toReal_ofNat] using hh
  let A := fun c X Z => normalizedBody (gauge K) W F (bodyCoreFive D Z ε) (Φ c X Z)
  refine full_transfer hC 5 U L hL A _ V a B (by decide) (by simpa only [Nat.cast_ofNat] using hv)
    ha ha' hB (fun Z => ∑ q, (gauge K (F q ∩ bodyCoreFive D Z ε q)).toReal)
    (fun M w Z hZ hw' => hvol M w Z ε hZ (by norm_num; exact hw')) ?_ (hbody F hF)
  intro c
  have hsel := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) (fun _ => false) C hf
    (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).1 5 (by decide) (by decide)
  refine tail_transfer_series hC 5 U c (T c) b hsel hU (A c) hA (hS c) hred hI C hf
    (by decide) (by decide) hb hb' ⟨a,E,Z₀,ha,ha',hE,hZ₀,fun X Z hX hZ => ?_⟩
  let I := Retained hC 5 U c (T c) b X Z
  let : Finite I := familyFinite hC U T b hred hI C hf 5 (by decide) (by decide) c X Z
  let : Fintype I := Fintype.ofFinite _
  obtain ⟨x,r,u,hu,hd,hl,hx,hdis,hst,hsx,hr,hφ⟩ := hfamily c X Z hX hZ
  let : ∀ i, Finite (stabilizer (PfaffianWeilBeta.Arch K) (r i)) := hst
  let : ∀ i, Finite (stabilizer (GroupFive K) (x i)) := fun i =>
    Nat.finite_of_card_ne_zero (by rw [hsx]; decide)
  have hh := (hcount x r u hu hd hl hx hdis Z ε (by linarith) he' hr).2
  rw [retained_mass x hsx] at hh
  refine normalized_bound (gauge K) W F _ _ (hfin F c X Z hX hZ hF) _ ?_ _ _ hh
  unfold bodyMass bodyIntegral
  refine Finset.sum_le_sum fun q _ => ?_
  let f := fun i g => multiplicityFive x r W i q g
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  have hm (i : I) : Measurable (f i) :=
    Measurable.tsum fun y => weight_measurable_all (r i) (embed y.val) W hw.isClosed.measurableSet
  change (∑ i, ENNReal.ofReal (localWeight (x i)) * ∫⁻ g in F q ∩ bodyCoreFive D Z ε q,
    f i g ∂gauge K) ≤ _
  simp_rw [←lintegral_const_mul _ (hm _)]
  rw [←lintegral_finsetSum (f:=fun i g => ENNReal.ofReal (localWeight (x i)) * f i g) _
    (fun i _ => measurable_const.mul (hm i))]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem₀ ((hF q).nullMeasurableSet.inter
    (hk Z ε q).isClosed.measurableSet.nullMeasurableSet)] with g hg
  rw [←tsum_fintype (L:=.unconditional I) (f:=fun i => ENNReal.ofReal (localWeight (x i))*f i g)]
  exact hφ q g hg.2

include hW hU hA hS hred hI hf hb hb' hL hH he he' hw hw₀ in
theorem pointwiseFive_for_series (Pred : (Fin 50 → K) → Prop) (hP : ∀ x, Pred x → Good cuspData5 x)
    (hInv : FisherPfaffianRelativeInvariantInput)
    (Z₀ : ℝ) (hZ₀ : 2 ≤ Z₀)
    (t : ℝ) (ht : 0 < t) (ht' : t < 5/6)
    (B : ClassGroup (𝓞 K) → Class K → ℝ) (hB : ∀ c q, 0 ≤ B c q)
    (hp : ∀ c X Z, 0 < X → Z₀ ≤ Z → ∀ q, 0 ≤ (localFactor K 5 / scalar K ^ 48).toReal*L X Z+B c q*Z^t)
    (hfamily : ∀ c X Z, 0 < X → Z₀ ≤ Z →
      let I := Retained hC 5 U c (T c) b X Z
      ∃ (x : I → Fin 50 → K) (r : I → Vectors K 50) (u : I → PfaffianWeilBeta.Arch K),
        (∀ i, u i • r i = embed (x i)) ∧ (∀ i, pfaffianDiscriminant (x i) ≠ 0) ∧
        (∀ i v, ∃ g : GroupFive (LocalField v), localVectorIntegral v (g • model (x i) v)) ∧
        (∀ i, OrbitFive Pred (x i)) ∧
        (∀ i j, x i ∈ MulAction.orbit (GroupFive K) (x j) → i = j) ∧
        (∀ i, Finite (stabilizer (PfaffianWeilBeta.Arch K) (r i))) ∧
        (∀ i, Nat.card (stabilizer (GroupFive K) (x i)) = 1) ∧
        (∀ i v j, ‖r i v j‖ ≤ H * height K (Real.log Z/60)) ∧
        ∀ q g, g ∈ bodyCoreFive D Z ε q →
          (∑' i, ENNReal.ofReal (localWeight (x i)) * multiplicityFive x r W i q g) ≤ pointwise (gauge K) W (fun q => (localFactor K 5 / scalar K ^ 48).toReal*L X Z+B c q*Z^t) q g)
    : OneSidedRank.RawUpper hC 5 U := by
  let := gauge_haar hW
  have hV := (Measure.measure_pos_of_mem_nhds (gauge K) hw₀).ne'
  have hfin := (hw.measure_lt_top (μ:=gauge K)).ne
  let Φ := fun c X Z => pointwise (gauge K) W (fun q => (localFactor K 5 / scalar K ^ 48).toReal*L X Z+B c q*Z^t)
  refine upperFive_for_series hC U T b hW hU hA hS hred hI C hf hb hb' L hL H ε hH he he'
    D W hw hw₀ Pred hP hInv Z₀ hZ₀ Φ ?_ hfamily ?_
  · intro F hF c
    have hm := volume_finite _ _ _ factor_nonzero (by simp : (5:ℝ≥0∞) ≠ ⊤) (volumesFive hW F hF)
    exact pointwise_transfer _ W hfin hV F (fun Z => bodyCoreFive D Z ε) hm
      L _ t Z₀ ht ht' hZ₀ (B c) (hB c) (hp c)
  · intro F c X Z _ _ hF
    have hm := volume_finite _ _ _ factor_nonzero (by simp : (5:ℝ≥0∞) ≠ ⊤) (volumesFive hW F hF)
    exact pointwise_finite _ W hfin F _ hm _

end Five

end SelmerRank.HigherSiegel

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
    (hA : MarkedSeriesConvergence K)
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
theorem window_upper_five_for_series (Pred : (Fin 50 → K) → Prop) (hP : ∀ x, Pred x → Good cuspData5 x)
    (hp : ∀ c : ClassGroup (𝓞 K), WindowPrecision (pfaffianScaledDiscriminantData hD) (fun v => localFive v hD N₀ (chosenContent c)) k)
    (hsel : ∀ c X Z, 0 < X → SelectedFive hC U c (T c) b X Z k hD N₀ (f c X))
    (hfamily : ∀ c X Z, 0 < X → 2 ≤ Z →
      let I := Retained hC 5 U c (T c) b X Z
      ∃ (x : I → Fin 50 → K) (r : I → Vectors K 50) (u : I → PfaffianWeilBeta.Arch K),
        (∀ i, u i • r i = embed (x i)) ∧
        (∀ i, invFive hD N₀ (x i) 0 = i.1.val.val.1 ∧ invFive hD N₀ (x i) 1 = i.1.val.val.2) ∧
        (∀ i v, solubleFive (model (x i) v)) ∧
        (∀ i v, ∃ g : GroupFive (LocalField v), localVectorIntegral v (g • model (x i) v)) ∧
        (∀ i, OrbitFive Pred (x i)) ∧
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
  refine pointwiseFive_for_series hC U T b hW hU hA hS hred hI C hf hs.positive hs.small _
    (pairEstimate_abs hC U hU L hL) H ε hH hs.eps_pos hs.eps_small D W hw hw₀ Pred hP hInv Z₀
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

end SelmerRank.HigherRecord

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal Topology
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant WeilPairAdmissible QuarticPoint
open HigherLocalModels CubicWeilUnfold HigherWeilLattice QuarticArchChart
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFive.finite
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance 2000] archActionFive
variable {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K))
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)

theorem layered_upper_five_for_series [Fintype (Class K)] (Pred : (Fin 50 → K) → Prop) (hP : ∀ x, Pred x → Good cuspData5 x) (hInv : FisherPfaffianRelativeInvariantInput)
    (hW : WeilPGL2Input K) (hU : ∀ X E, U X E = 0 ∨ U X E = 1)
    (hA : MarkedSeriesConvergence K)
    (hS : ∀ c, wildPlaces K ∪ contentSupport (chosenContent c) ⊆ T c)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (L : ℝ → ℝ → ℝ) (hL : PairEstimate hC U L)
    (hBW : BarroeroWidmerProjectionInput) (k : ℕ) (hk : 0 < k)
    (D : ∀ q : Class K, CoverFive q)
    (f : ClassGroup (𝓞 K) → ℝ → Labels K 50 k → ArchPair K → ℝ)
    (b ε t : ℝ) (hs : WindowPowers 50 60 (Module.finrank ℚ K) k b ε t)
    (hp : ∀ c : ClassGroup (𝓞 K), WindowPrecision (pfaffianScaledDiscriminantData hD) (fun v => localFive v hD N₀ (chosenContent c)) k)
    (hsel : ∀ c X Z, 0 < X → SelectedFive hC U c (T c) b X Z k hD N₀ (cut k (invFive hD N₀) (f c X)))
    (htest : JointShellTest (D:=pfaffianScaledDiscriminantData hD) T (fun a v => localFive v hD N₀ a) PfaffianWeilSection.sectionJacobian 5 k f L)
    (hmodels : RetainedModelsFiveFor hC U T hD N₀ Pred b) :
    OneSidedRank.RawUpper hC 5 U := by
  obtain ⟨H,hH,h,hr⟩ := common_five_radius (K:=K)
  obtain ⟨m,n,F,hF,p,he,hV⟩ := parameter_five hW h f (parameter_region (G:=PfaffianWeilBeta.Arch K) f htest.1)
  let a := fun j : LayerFive K => ((5^Module.finrank ℚ K:ℕ):ℝ)⁻¹
  have ha : ∀ j, 0 ≤ a j := fun _ => by unfold a; positivity
  refine window_upper_five_for_series hC U T hW hU hA hS hred hI C hf L hL H hH hBW a ha k hk
    hInv hD N₀ D (pivotFive K) pivot_five.1 pivot_five.2 F hF (fun c X => cut k (invFive hD N₀) (f c X)) b ε t hs Pred hP hp hsel ?_
  intro c X Z hX hZ
  have hz : 0 < Z := lt_of_lt_of_le (by norm_num) hZ
  obtain ⟨x,hx,hsol,hl,hex,hd,hrat,hm⟩ := hmodels c X Z hX hZ
  let I := Retained hC 5 U c (T c) b X Z
  choose hc u hu using hm
  let r := fun i : I => h c Z • sectionAt (sectionsFive K) (archPairOf i.1.val)
  have hcard (i : I) : 5^Module.finrank ℚ K ≤ Nat.card (stabilizer (PfaffianWeilBeta.Arch K) (r i)) := by
    rw [section_stabilizer]
    exact hc i
  have hsample (i : I) := (retained_sample hC c X Z 5 U (T c) b i).1
  refine ⟨x,r,fun i => u i * (h c Z )⁻¹,fun i => by rw [mul_smul,inv_smul_smul]; exact hu i,
    hx,hsol,hl,hex,hd,fun i => Nat.finite_of_card_ne_zero (Nat.ne_of_gt
      (lt_of_lt_of_le (by positivity) (hcard i))),hrat,
    fun i => hr c Z hz _ (hsample i) ,fun q g _ => ?_⟩
  let B := {z | quarticShellSlice (chosenContent c) Z z}
  let p₀ := fun j => p (c,X,Z,g,none) j
  let p₁ := fun j l => p (c,X,Z,g,some l) j
  have h₀ (j) : region F (p₀ j) = windowFive (h c Z) g (pivotFive K) B j := he _ _
  have h₁ (j l) : region F (p₁ j l) =
      windowFive (h c Z) g (pivotFive K) {z ∈ B | f c X l z = 1} j := he _ _
  have hreg : ∀ z ∈ B, archRegular z := fun _ hz => hz.1.1
  refine ⟨p₁,p₀,fun j l => ?_,fun j y hy => ?_,fun y j hy => ?_,fun i y _ => ?_,
    fun y j l hy hsel' => ?_,?_⟩
  · rw [h₀,h₁]
    exact window_mono (sectionsFive K) (h c Z) g _ _ (fun _ hz => hz.1)
  · rw [h₀] at hy
    exact layer_box_five _ _ _ _ _ (hr c Z hz) j y hy
  · rw [h₀] at hy
    exact (window_test_five hInv hD N₀ _ _ _ _ hreg j y hy k (f c X)).1
  · simp_rw [h₀]
    exact layer_weight_five _ _ _ B _ (hsample i) y (r i) rfl (hcard i)
  · rw [h₀] at hy
    rw [h₁]
    exact (window_test_five hInv hD N₀ _ _ _ _ hreg j y hy k (f c X)).2 l hsel'
  · exact htest.2 _ a ha m n F _ c X Z hX hz p₁ (fun l => hV (c,X,Z,g,some l))

end SelmerRank.HigherRecord

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant WeilPairAdmissible QuarticPoint
open HigherLocalComparison HigherLocalModels CubicWeilUnfold HigherWeilLattice QuarticComparison
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance] CoverFive.finite
variable {K : Type} [Field K] [NumberField K] [Fintype (Class K)]
    (hC : LocalConductorInput K)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K))
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (hW : WeilPGL2Input K) (hA : MarkedSeriesConvergence K)
    (hS : ∀ c, wildPlaces K ∪ contentSupport (chosenContent c) ⊆ T c)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (D : ∀ q : Class K, CoverFive q)
    (hlocal : ∀ c, LocalShellData (pfaffianActualInvariantPair hD N₀) 6 (chosenContent c) (T c)
      (fun v => localFive v hD N₀ (chosenContent c)) (fun v => (invFive hD N₀) ∘ castIntegral v 50) PfaffianWeilSection.sectionJacobian 5)

include hInv hW hA hS hred hI hf hBW D hlocal in
theorem unit_upper_five_for_series (Pred : (Fin 50 → K) → Prop) (hPred : ∀ x, Pred x → Good cuspData5 x) (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hM : ∀ b, 0 < b → RetainedModelsFiveFor hC (fun _ _ => 1) T hD N₀ Pred b) :
    OneSidedRank.RawUpper hC 5 (fun _ _ => 1) := by
  obtain ⟨k,hk,hc,hp,b,ε,t,hs⟩ := window_precision_five (K:=K) hInv hD N₀ (CubicPoint.cubicConductorPrecision hC hSt hP)
  have hExc : ∀ c, wildPlaces K ⊆ T c := fun c _ hv => hS c (Finset.mem_union_left _ hv)
  exact layered_upper_five_for_series hC _ T hD N₀ Pred hPred hInv hW (fun _ _ => Or.inr rfl) hA hS hred hI C hf _
    (unit_estimate_series hC hBW.basic hA hSt hP) hBW k hk D _ b ε t hs hp
    (fun c X Z _ => selected_unit_five hC c (T c) b X Z k hInv hD N₀ hSt hP hc (hExc c))
    (joint_unit (pfaffianActualInvariantPair hD N₀) 6 hC T (fun a v => localFive v hD N₀ a)
      (fun v => (invFive hD N₀) ∘ castIntegral v 50) PfaffianWeilSection.sectionJacobian 5 k hlocal hSt hP hc hExc)
    (hM b hs.positive)

include hInv hW hA hS hred hI hf hBW D hlocal in
theorem cell_upper_five_for_series (Pred : (Fin 50 → K) → Prop) (hPred : ∀ x, Pred x → Good cuspData5 x) (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) (hR : LocalRootStability R)
    (hT : ∀ c, i.1.1 ⊆ T c)
    (hM : ∀ b, 0 < b → RetainedModelsFiveFor hC (fun X E => ind (actualCellInside R H Γ i X E)) T hD N₀ Pred b) :
    OneSidedRank.RawUpper hC 5 (fun X E => ind (actualCellInside R H Γ i X E)) := by
  obtain ⟨k,hk,hc,hp,b,ε,t,hs⟩ := window_precision_five (K:=K) hInv hD N₀ (CubicPoint.cubicCellPrecision R H Γ i hR)
  exact layered_upper_five_for_series hC _ T hD N₀ Pred hPred hInv hW (fun X E => by unfold ind; split <;> simp)
    hA hS hred hI C hf _ (cell_estimate_series hC R H Γ i hR hBW.basic hA) hBW k hk D _
    b ε t hs hp (fun c X Z hX => selected_cell_five hC c (T c) b X Z k hInv hD N₀ R H Γ i hR hc (hT c) hX)
    (joint_cell (pfaffianActualInvariantPair hD N₀) 6 hC T (fun a v => localFive v hD N₀ a)
      (fun v => (invFive hD N₀) ∘ castIntegral v 50) PfaffianWeilSection.sectionJacobian 5 k hlocal R H Γ i hR hc hT)
    (hM b hs.positive)

end SelmerRank.HigherRecord

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant WeilPairAdmissible QuarticPoint
open HigherLocalComparison HigherLocalModels CubicWeilUnfold HigherWeilLattice QuarticComparison
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
attribute [local instance] CoverFive.finite
variable {K : Type} [Field K] [NumberField K] [Fintype (Class K)]
    (hC : LocalConductorInput K)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K))
    (hW : WeilPGL2Input K) (hA : MarkedSeriesConvergence K)
    (hS : ∀ c, wildPlaces K ∪ contentSupport (chosenContent c) ⊆ T c)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hBW : BarroeroWidmerProjectionInput)
    (D : ∀ q : Class K, CoverFive q)
    (hMattuck : MattuckInput K)
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit)
    (hF : ∀ v : FinitePrime K, v ∉ wildPlaces K → FisherSadekFivePoint v N₀)
    (hLine : StableLineInput K 5)

include hW hA hS hred hI hf hBW D hMattuck hInv hD N₀ hB hF hLine in
theorem actual_unit_upper_five_series (hSt : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC) :
    OneSidedRank.RawUpper hC 5 (fun _ _ => 1) :=
  unit_upper_five_for_series hC T hInv hD N₀ hW hA hS hred hI C hf hBW D
    (fun c => pfaffian_local_shell _ _ hInv hD N₀ hB hMattuck (actual_low_five hInv N₀ hF)
      (fun _ hv => hS c (Finset.mem_union_left _ hv))
      (fun _ hv => hS c (Finset.mem_union_right _ hv)))
    TransportFive (transport_five_good hInv hD N₀) hSt hP (fun b _ => retained_models_five hInv hD N₀ hB hC _ T b hLine)

include hW hA hS hred hI hf hBW D hMattuck hInv hD N₀ hB hF hLine in
theorem actual_cell_upper_five_series (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) (hR : LocalRootStability R)
    (hT : ∀ c, i.1.1 ⊆ T c) :
    OneSidedRank.RawUpper hC 5 (fun X E => ind (actualCellInside R H Γ i X E)) :=
  cell_upper_five_for_series hC T hInv hD N₀ hW hA hS hred hI C hf hBW D
    (fun c => pfaffian_local_shell _ _ hInv hD N₀ hB hMattuck (actual_low_five hInv N₀ hF)
      (fun _ hv => hS c (Finset.mem_union_left _ hv))
      (fun _ hv => hS c (Finset.mem_union_right _ hv)))
    TransportFive (transport_five_good hInv hD N₀) R H Γ i hR hT (fun b _ => retained_models_five hInv hD N₀ hB hC _ T b hLine)

end SelmerRank.HigherRecord
