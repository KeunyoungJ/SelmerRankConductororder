import SelmerRank.HigherWeilExact
import SelmerRank.FiniteLawSupport

/-! Unfold the nonzero marked vectors between the two sets of actual
rational lattice representatives. All integrals and sums are nonnegative.
Neither bounded support nor integrability of the test function is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilFinite (Ideals VecMem Arrow)
open SelmerRank.CubicWeilArch (archGauge)
open SelmerRank.CubicWeilUnfold (Arch Regular right right_mul right_one right_preserving countable_GL)
open SelmerRank.QuarticArchChart
open SelmerRank.QuarticPoint SelmerRank.CubicPoint
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.HigherWeilUnfold
open HigherWeilClasses HigherWeilMarked

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

omit [NeZero n] in
theorem countable_src (n : ℕ) (K : Type) [Field K] [NumberField K] : Countable (Src n K) := by
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  unfold Src HigherWeilLattice.RationalVectors
  infer_instance

omit [NeZero n] in
theorem countable_dst (n : ℕ) (K : Type) [Field K] [NumberField K] : Countable (Dst n K) := by
  let := finitePrime_countable (K:=K)
  let : Countable (NonzeroIntegralIdeal K) := idealExponentList_injective.countable
  let ι (J : IntegralContent K) : NonzeroIntegralIdeal K :=
    ⟨J.val,nonZeroDivisors.ne_zero J.property⟩
  have hi : Function.Injective ι :=
    fun _ _ h => Subtype.ext (congrArg (fun I : NonzeroIntegralIdeal K => I.val) h)
  let : Countable (IntegralContent K) := hi.countable
  unfold Dst
  infer_instance

private theorem sum_parts {X ι : Type} [MeasurableSpace X] [Countable ι]
    (μ : Measure X) (S : Set X) (hS : MeasurableSet S) (T : ι → Set X)
    (hT : ∀ i, MeasurableSet (T i)) (hsub : ∀ i, T i ⊆ S)
    (hcover : ∀ᵐ x ∂μ, x ∈ S → ∃! i, x ∈ T i)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in S, f x ∂μ) = ∑' i, ∫⁻ x in T i, f x ∂μ := by
  rw [← lintegral_indicator hS]
  simp_rw [← lintegral_indicator (hT _)]
  rw [← lintegral_tsum (fun i => (hf.indicator (hT i)).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [hcover] with x hx
  by_cases h : x ∈ S
  · obtain ⟨i,hi,hu⟩ := hx h
    rw [tsum_eq_single i (fun j hj => indicator_of_notMem (fun hj' => hj (hu j hj')) _),
      indicator_of_mem hi,indicator_of_mem h]
  · rw [indicator_of_notMem h]
    have he (i : ι) : (T i).indicator f x = 0 := indicator_of_notMem (fun hx' : x ∈ T i => h (hsub i hx')) _
    simp [he]


private def part (a : Src n K) (b : Dst n K) (g : GL (Fin (n+1)) K) : Set (Arch (n+1) K) :=
  {G | G ∈ src a ∧ Rel a b g ∧ right g G ∈ dst b}

private def back (a : Src n K) (b : Dst n K) (g : GL (Fin (n+1)) K) : Set (Arch (n+1) K) :=
  {G | G ∈ dst b ∧ Rel a b g ∧ right g⁻¹ G ∈ src a}


private theorem part_measurable (a : Src n K) (b : Dst n K) (g : GL (Fin (n+1)) K) :
    MeasurableSet (part a b g) :=
  (src_measurable a).inter ((MeasurableSet.const (Rel a b g)).inter
    ((dst_measurable b).preimage (right_preserving g).measurable))

private theorem back_measurable (a : Src n K) (b : Dst n K) (g : GL (Fin (n+1)) K) :
    MeasurableSet (back a b g) :=
  (dst_measurable b).inter ((MeasurableSet.const (Rel a b g)).inter
    ((src_measurable a).preimage (right_preserving g⁻¹).measurable))

private theorem part_preimage (a : Src n K) (b : Dst n K) (g : GL (Fin (n+1)) K) :
    part a b g = right g ⁻¹' back a b g := by
  ext G
  simp only [part,back,mem_ofPred_eq,mem_preimage,right_mul,mul_inv_cancel,right_one]
  tauto

private theorem part_cover (a : Src n K) :
    ∀ᵐ G ∂archGauge K (n+1), G ∈ src a →
      ∃! p : Dst n K × GL (Fin (n+1)) K, G ∈ part a p.1 p.2 := by
  by_cases ha : VecMem (source a) a.2.val
  · filter_upwards [forward_exact a ha] with G h
    intro hG
    obtain ⟨p,hp,hu⟩ := h
    exact ⟨p,⟨hG,hp⟩,fun q hq => hu q hq.2⟩
  · exact Eventually.of_forall fun _ hx => (ha hx.1).elim

private theorem back_cover (b : Dst n K) :
    ∀ᵐ G ∂archGauge K (n+1), G ∈ dst b →
      ∃! p : Src n K × GL (Fin (n+1)) K, G ∈ back p.1 b p.2 := by
  filter_upwards [backward_exact b] with G h
  intro hG
  obtain ⟨p,hp,hu⟩ := h
  exact ⟨p,⟨hG,hp⟩,fun q hq => hu q hq.2⟩

theorem unfold_marked
    (f : Ideals (n+1) K → (Fin (n+1) → K) → Arch (n+1) K → ℝ≥0∞)
    (hf : ∀ A z, Measurable (f A z))
    (hinv : ∀ A B g z G, Arrow A B g → Regular G →
      f A (g.val *ᵥ z) G = f B z (right g G)) :
    (∑' a : Src n K, ∫⁻ G in src a, f (source a) a.2.val G ∂archGauge K (n+1)) =
      ∑' b : Dst n K, ∫⁻ G in dst b, f (target b) (e₁ K) G ∂archGauge K (n+1) := by
  let : Countable (Src n K) := countable_src n K
  let : Countable (Dst n K) := countable_dst n K
  let : Countable (GL (Fin (n+1)) K) := countable_GL K (n+1)
  have h₁ (a : Src n K) :
      (∫⁻ G in src a, f (source a) a.2.val G ∂archGauge K (n+1)) =
      ∑' (b : Dst n K) (g : GL (Fin (n+1)) K),
        ∫⁻ G in part a b g, f (source a) a.2.val G ∂archGauge K (n+1) := by
    rw [← ENNReal.tsum_prod]
    exact sum_parts (archGauge K (n+1)) (src a) (src_measurable a)
      (fun p : Dst n K × GL (Fin (n+1)) K => part a p.1 p.2)
      (fun p => part_measurable a p.1 p.2) (fun _ _ hx => hx.1)
      (part_cover a) (f (source a) a.2.val) (hf _ _)
  have h₂ (b : Dst n K) :
      (∫⁻ G in dst b, f (target b) (e₁ K) G ∂archGauge K (n+1)) =
      ∑' (a : Src n K) (g : GL (Fin (n+1)) K),
        ∫⁻ G in back a b g, f (target b) (e₁ K) G ∂archGauge K (n+1) := by
    rw [← ENNReal.tsum_prod]
    exact sum_parts (archGauge K (n+1)) (dst b) (dst_measurable b)
      (fun p : Src n K × GL (Fin (n+1)) K => back p.1 b p.2)
      (fun p => back_measurable p.1 b p.2) (fun _ _ hx => hx.1)
      (back_cover b) (f (target b) (e₁ K)) (hf _ _)
  simp_rw [h₁,h₂]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => tsum_congr fun a => tsum_congr fun g => ?_
  rw [← (right_preserving g).setLIntegral_comp_preimage (back_measurable a b g) (hf (target b) (e₁ K)),
    ← part_preimage]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (part_measurable a b g)] with G hG
  have h : Rel a b g := hG.2.1
  rw [← h.2]
  exact hinv _ _ _ _ _ h.1 (D_regular _ hG.1.2)

end SelmerRank.HigherWeilUnfold
