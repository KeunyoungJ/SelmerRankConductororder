import SelmerRank.CubicWeilExact
import SelmerRank.FiniteLawSupport

/-! Unfold the nonzero marked vectors between the two sets of actual
rational lattice representatives. All integrals and sums are nonnegative.
Neither bounded support nor integrability of the test function is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilFinite SelmerRank.CubicWeilArch SelmerRank.QuarticArchChart
open SelmerRank.QuarticPoint SelmerRank.CubicPoint
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.CubicWeilUnfold

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

theorem countable_src (K : Type) [Field K] [NumberField K] : Countable (Src K) := by
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  let : Finite (CubicAdelicClass K) := cubicAdelicClass_finite
  unfold Src CubicWeilValue.RationalVectors
  infer_instance

theorem countable_dst (K : Type) [Field K] [NumberField K] : Countable (Dst K) := by
  let : Finite (QuarticAdelicClass K) := quarticAdelicClass_finite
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

variable (F : Family₃ K) (H : Family₂ K)

private def part (a : Src K) (b : Dst K) (g : GL (Fin 3) K) : Set (Arch 3 K) :=
  {G | G ∈ src F a ∧ Rel a b g ∧ right g G ∈ dst H b}

private def back (a : Src K) (b : Dst K) (g : GL (Fin 3) K) : Set (Arch 3 K) :=
  {G | G ∈ dst H b ∧ Rel a b g ∧ right g⁻¹ G ∈ src F a}

variable (hF : ∀ q, MeasurableSet (F q)) (hH : ∀ i, MeasurableSet (H i))

include hF hH in
private theorem part_measurable (a : Src K) (b : Dst K) (g : GL (Fin 3) K) :
    MeasurableSet (part F H a b g) :=
  (src_measurable F hF a).inter ((MeasurableSet.const (Rel a b g)).inter
    ((dst_measurable H hH b).preimage (right_preserving g).measurable))

include hF hH in
private theorem back_measurable (a : Src K) (b : Dst K) (g : GL (Fin 3) K) :
    MeasurableSet (back F H a b g) :=
  (dst_measurable H hH b).inter ((MeasurableSet.const (Rel a b g)).inter
    ((src_measurable F hF a).preimage (right_preserving g⁻¹).measurable))

private theorem part_preimage (a : Src K) (b : Dst K) (g : GL (Fin 3) K) :
    part F H a b g = right g ⁻¹' back F H a b g := by
  ext G
  simp only [part,back,mem_ofPred_eq,mem_preimage,right_mul,mul_inv_cancel,right_one]
  tauto

private theorem part_cover (hHexact : exact₂ H) (a : Src K) :
    ∀ᵐ G ∂archGauge K 3, G ∈ src F a →
      ∃! p : Dst K × GL (Fin 3) K, G ∈ part F H a p.1 p.2 := by
  by_cases ha : VecMem (source a) a.2.val
  · filter_upwards [forward_exact H hHexact a ha] with G h
    intro hG
    obtain ⟨p,hp,hu⟩ := h
    exact ⟨p,⟨hG,hp⟩,fun q hq => hu q hq.2⟩
  · exact Eventually.of_forall fun _ hx => (ha hx.1).elim

private theorem back_cover (hFexact : exact₃ F) (b : Dst K) :
    ∀ᵐ G ∂archGauge K 3, G ∈ dst H b →
      ∃! p : Src K × GL (Fin 3) K, G ∈ back F H p.1 b p.2 := by
  filter_upwards [backward_exact F hFexact b] with G h
  intro hG
  obtain ⟨p,hp,hu⟩ := h
  exact ⟨p,⟨hG,hp⟩,fun q hq => hu q hq.2⟩

include hF hH in
theorem unfold_marked (hFexact : ∀ q x,
      ∃! t : cubicBetaArchGroup (cubicAdelicNormalizedBeta q), t.val * x ∈ F q)
    (hHexact : ∀ i x, ∃! t : quarticBetaArchGroup i, t.val * x ∈ H i)
    (f : Ideals 3 K → (Fin 3 → K) → Arch 3 K → ℝ≥0∞)
    (hf : ∀ A z, Measurable (f A z))
    (hinv : ∀ A B g z G, Arrow A B g → Regular G →
      f A (g.val *ᵥ z) G = f B z (right g G)) :
    (∑' a : Src K, ∫⁻ G in src F a, f (source a) a.2.val G ∂archGauge K 3) =
      ∑' b : Dst K, ∫⁻ G in dst H b, f (target b) (e₁ K) G ∂archGauge K 3 := by
  let : Countable (Src K) := countable_src K
  let : Countable (Dst K) := countable_dst K
  let : Countable (GL (Fin 3) K) := countable_GL K 3
  have h₁ (a : Src K) :
      (∫⁻ G in src F a, f (source a) a.2.val G ∂archGauge K 3) =
      ∑' (b : Dst K) (g : GL (Fin 3) K),
        ∫⁻ G in part F H a b g, f (source a) a.2.val G ∂archGauge K 3 := by
    rw [← ENNReal.tsum_prod]
    exact sum_parts (archGauge K 3) (src F a) (src_measurable F hF a)
      (fun p : Dst K × GL (Fin 3) K => part F H a p.1 p.2)
      (fun p => part_measurable F H hF hH a p.1 p.2) (fun _ _ hx => hx.1)
      (part_cover F H hHexact a) (f (source a) a.2.val) (hf _ _)
  have h₂ (b : Dst K) :
      (∫⁻ G in dst H b, f (target b) (e₁ K) G ∂archGauge K 3) =
      ∑' (a : Src K) (g : GL (Fin 3) K),
        ∫⁻ G in back F H a b g, f (target b) (e₁ K) G ∂archGauge K 3 := by
    rw [← ENNReal.tsum_prod]
    exact sum_parts (archGauge K 3) (dst H b) (dst_measurable H hH b)
      (fun p : Src K × GL (Fin 3) K => back F H p.1 b p.2)
      (fun p => back_measurable F H hF hH p.1 b p.2) (fun _ _ hx => hx.1)
      (back_cover F H hFexact b) (f (target b) (e₁ K)) (hf _ _)
  simp_rw [h₁,h₂]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => tsum_congr fun a => tsum_congr fun g => ?_
  rw [← (right_preserving g).setLIntegral_comp_preimage (back_measurable F H hF hH a b g) (hf (target b) (e₁ K)),
    ← part_preimage]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (part_measurable F H hF hH a b g)] with G hG
  have h : Rel a b g := hG.2.1
  rw [← h.2]
  exact hinv _ _ _ _ _ h.1 hG.1.2.1

end SelmerRank.CubicWeilUnfold
