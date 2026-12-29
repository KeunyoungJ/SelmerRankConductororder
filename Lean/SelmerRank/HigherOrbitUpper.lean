import SelmerRank.HigherOrbitTail
import SelmerRank.HigherPointwiseShell

/-! Use the uniform orbit estimate on the compact part of the
fundamental domain. -/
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
    (hA : OpenAITheoremAForFixedExtension K)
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
theorem upperFive_for (Pred : (Fin 50 → K) → Prop) (hP : ∀ x, Pred x → Good cuspData5 x)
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
  refine tail_transfer hC 5 U c (T c) b hsel hU (A c) hA (hS c) hred hI C hf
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
theorem pointwiseFive_for (Pred : (Fin 50 → K) → Prop) (hP : ∀ x, Pred x → Good cuspData5 x)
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
  refine upperFive_for hC U T b hW hU hA hS hred hI C hf hb hb' L hL H ε hH he he'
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
