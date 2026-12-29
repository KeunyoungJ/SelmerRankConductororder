import SelmerRank.HigherLayerSignedFive
import SelmerRank.HigherBadEstimateFive
import SelmerRank.HigherBetaSignedFive
import SelmerRank.HigherBodySigned

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField MeasureTheory MulAction Set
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


open QuarticComparison CubicWeilFinite

theorem signed_raw_five [Fintype (Class K)] (Pred : (Fin 50 → K) → Prop)
    (hPred : ∀ x, Pred x → Good cuspData5 x)
    (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hB₀ : BhargavaHoPfaffianOrbit)
    (hW : WeilPGL2Input K) (hU : ∀ X E, U X E = 0 ∨ U X E = 1)
    (hA : OpenAITheoremAForFixedExtension K)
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
    (htest : JointShellEquality (D:=(pfaffianScaledDiscriminantData hD)) T (fun a v => localFive v hD N₀ a) PfaffianWeilSection.sectionJacobian 5 k f L)
    (hmodels : RetainedWithTransportFiveFor hC U T hD N₀ Pred b)
    (hLow : LowFive K) (hL₀ : ∀ X Z, 0 < X → 0 < Z → 0 ≤ L X Z)
    (hbad : BadEstimateFive hC U T hD N₀ D b ε k f) :
    UniformShellSaving (Centered.rawDifference hC 5 5 U) := by
  obtain ⟨H,h,hH,hr₀,m,n,F,hF,p,empty,hEmpty,hEq,hdata⟩ := signed_data_five hC U T Pred hInv hD N₀ hB₀ hW L k f b hsel htest hmodels
  let W := pivotFive K
  have hw : IsCompact W := pivot_five.1
  let := gauge_haar hW
  have hμ := (Measure.measure_pos_of_mem_nhds (gauge K) pivot_five.2).ne'
  have hμ' := (hw.measure_lt_top (μ:=gauge K)).ne
  have hμ₀ := ENNReal.toReal_pos hμ hμ'
  obtain ⟨F₀,E,B,hE,hB,hdom,hc,hvol,hcount⟩ := normalizedFive_core_for Pred hPred hW hInv D W hw pivot_five.2 H hH
  let a := ((50:ℝ)-ε)/60
  have ha : 0 < a := by dsimp [a]; linarith [hs.eps_small]
  have ha' : a < 5/6 := by dsimp [a]; linarith [hs.eps_pos]
  let V := (∑ q, gauge K (F₀ q)).toReal
  let α := (localFactor K 5 / scalar K ^ 48).toReal
  have hv : α * V = 5 := by
    have hh := congrArg ENNReal.toReal (volumesFive hW F₀ hdom)
    simpa only [α,V,ENNReal.toReal_mul,ENNReal.toReal_ofNat] using hh
  obtain ⟨r,C₀,Z₀,hr,hr',hC₀,hZ₀,hb⟩ := hbad h F₀ ⟨H,hH,hr₀⟩ hdom
  let coeff := fun _ : LayerFive K => ((5^Module.finrank ℚ K:ℕ):ℝ)⁻¹
  have hcoeff : ∀ j, 0 ≤ coeff j := fun _ => by unfold coeff; positivity
  have hu (c : ClassGroup (𝓞 K)) (q : Class K) := beta_signed_five hC U c (T c) b ε t
    coeff hcoeff hBW k hk H hH _ hμ' hμ hInv hD N₀ D W hw q F hF hs (fun j => hp c (T c) j) hLow
    (fun v hv => hS c (Finset.mem_union_left _ hv)) (fun v hv => hS c (Finset.mem_union_right _ hv)) empty hEmpty
  choose d G hG hd hβ using hu
  let A := fun c X Z => (Nat.card (Retained hC 5 U c (T c) b X Z):ℝ)
  have hfin := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) (fun _ => false) C hf
    (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).1 5 (by decide) (by decide)
  refine signed_raw_transfer hC 5 U L hL A α V a B (by simpa only [Nat.cast_ofNat] using hv)
    ha ha' hB (fun Z => ∑ q, (gauge K (F₀ q ∩ bodyCoreFive D Z ε q)).toReal)
    (fun M w Z hZ hw' => hvol M w Z ε hZ (by norm_num; exact hw'))
    (signed_tail_transfer hC 5 U T b hfin hU hA hS hred hI C hf (by decide) (by decide) hs.positive hs.small) ?_
  intro c
  let b₀ := max a (max t r)
  let C₁ := E + (∑ q, G c q) * V + (Fintype.card (Class K):ℝ)*C₀/(gauge K W).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨b₀,C₁,Z₀,ha.trans_le (le_max_left _ _),max_lt ha' (max_lt hs.exponent_small hr'),
    add_nonneg (add_nonneg hE (mul_nonneg (Finset.sum_nonneg fun q _ => hG c q) hV))
      (div_nonneg (by positivity) hμ₀.le),hZ₀,fun X Z hX hZ => ?_⟩
  dsimp only
  have hz := hZ₀.trans hZ
  have hz₁ : 1 ≤ Z := by linarith
  have hz' : 0 < Z := by linarith
  let I := Retained hC 5 U c (T c) b X Z
  let : Finite I := familyFinite hC U T b hred hI C hf 5 (by decide) (by decide) c X Z
  let : Fintype I := Fintype.ofFinite _
  obtain ⟨x,v,u,hu',ht,hx,hsol,hl,hx',hd',hst,hrat,hv',hwin⟩ := hdata c X Z hX hz
  let : ∀ i, Finite (stabilizer (PfaffianWeilBeta.Arch K) (v i)) := hst
  let : ∀ i, Finite (stabilizer (GroupFive K) (x i)) := fun i => Nat.finite_of_card_ne_zero ((hrat i).trans_ne one_ne_zero)
  have htail := (hcount x v u hu' (fun i => discr_five hD N₀ _ (by rw [regular,(hx i).1,(hx i).2]; exact i.1.val.property))
    hl hx' hd' Z ε hz₁ hs.eps_small hv')
  rw [retained_mass x hrat] at htail
  choose P hP using (fun q => hβ c q Z hz₁)
  choose e he he' using (fun q => hb c q X Z hX hZ x ht (d c q) (hd c q) (P q))
  have hμF (q : Class K) : gauge K (F₀ q ∩ bodyCoreFive D Z ε q) ≠ ⊤ :=
    ne_top_of_le_ne_top (hc Z ε q).measure_lt_top.ne (measure_mono inter_subset_right)
  have hvF (q : Class K) : (gauge K (F₀ q ∩ bodyCoreFive D Z ε q)).toReal ≤ V := by
    refine ENNReal.toReal_mono ?_ ((measure_mono inter_subset_left).trans
      (Finset.single_le_sum (f:=fun d => gauge K (F₀ d)) (fun _ _ => zero_le) (Finset.mem_univ q)))
    exact ENNReal.sum_ne_top.mpr (fun d _ => volume_finite _ _ _ factor_nonzero
      (by simp : (5:ℝ≥0∞) ≠ ⊤) (volumesFive hW F₀ hdom) d)
  have hM : 0 ≤ α*L X Z := mul_nonneg ENNReal.toReal_nonneg (hL₀ X Z hX hz')
  let w := fun i => ENNReal.ofReal (localWeight (x i))
  let F₁ := multiplicityFive x v W
  let error := fun q g => ENNReal.ofReal (|(∑ i, w i * F₁ i q g).toReal - (gauge K W).toReal * (α*L X Z)| - (gauge K W).toReal * (G c q * Z^t))
  have herr (q : Class K) (g : PfaffianWeilBeta.Arch K) (hg : g ∈ F₀ q ∩ bodyCoreFive D Z ε q) :
      (∑ i, w i * F₁ i q g) ≠ ⊤ ∧ error q g ≤ e q g := by
    obtain ⟨hsub,hbox,hreg,harch,hψ,hmain⟩ := hwin q g
    obtain ⟨_,hfin,herr⟩ := hP q X x v g hg.2 hx hsol hd' hv' _ _ hsub hbox hreg harch hψ _ hM hmain
    rw [tsum_fintype] at hfin herr
    refine ⟨hfin,?_⟩
    have hx₀ := he q g hg
    dsimp only at hx₀
    have heA : (fun j l => region F (p (c,X,Z,g,some l) j)) = (fun j l => windowFive (h c Z) g (pivotFive K)
      (cutDomain (chosenContent c) Z (f c X) (some l)) j) :=
      funext fun j => funext fun l => hEq (c,X,Z,g,some l) j
    have heB : (fun j => region F (p (c,X,Z,g,none) j)) = (fun j => windowFive (h c Z) g (pivotFive K)
      (cutDomain (chosenContent c) Z (f c X) none) j) :=
      funext fun j => hEq (c,X,Z,g,none) j
    rw [←heA,←heB] at hx₀
    exact le_trans (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mpr herr)) hx₀
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  have hbody := body_signed (gauge K) W F₀ (bodyCoreFive D Z ε) hμ₀ hμF
    (fun i => ENNReal.ofReal (localWeight (x i))) (multiplicityFive x v W)
    (fun i q => Measurable.tsum fun y => weight_measurable_all (v i) (embed y.val) W hw.measurableSet)
    error (G c) (hG c) (Z^t) (α*L X Z) (by positivity) hM (by
      intro q
      filter_upwards [ae_restrict_mem₀ ((hdom q).nullMeasurableSet.inter
        (hc Z ε q).isClosed.measurableSet.nullMeasurableSet)] with g hg
      refine ⟨(herr q g hg).1,?_⟩
      dsimp only [error]
      rw [ENNReal.toReal_ofReal']
      linarith [le_max_left (|(∑ i, w i * F₁ i q g).toReal - (gauge K W).toReal * (α*L X Z)| -
        (gauge K W).toReal * (G c q * Z^t)) 0]) _
    (fun q => (lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem₀ ((hdom q).nullMeasurableSet.inter
        (hc Z ε q).isClosed.measurableSet.nullMeasurableSet)] with g hg using (herr q g hg).2)).trans (he' q))
    (by positivity) V hvF
  rw [mul_assoc α, mul_comm (L X Z),←mul_assoc] at hbody
  have htail₁ := (abs_of_nonneg htail.1).trans_le htail.2
  refine (abs_sub_le _ _ _).trans (add_le_add htail₁ hbody) |>.trans ?_
  rw [show C₁*Z^b₀ = E*Z^b₀ + (∑ q, G c q)*V*Z^b₀ + (Fintype.card (Class K):ℝ)*(C₀*Z^b₀)/(gauge K W).toReal by
    dsimp [C₁]; ring]
  rw [←add_assoc]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz₁ (le_max_left _ _)) hE
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hz₁ ((le_max_left t r).trans (le_max_right a _)))
      (mul_nonneg (Finset.sum_nonneg fun q _ => hG c q) hV)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz₁ ((le_max_right t r).trans (le_max_right a _))) hC₀)
      (Nat.cast_nonneg _)) hμ₀.le

end SelmerRank.HigherRecord

