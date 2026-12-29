import SelmerRank.CubicWeilUnfold

set_option autoImplicit false
set_option maxHeartbeats 1400000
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

open CubicWeilUnit

theorem regular_measurable : MeasurableSet {G : Arch m K | CubicWeilUnfold.Regular G} := by
  simp only [CubicWeilUnfold.Regular,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro v
  have hc : Continuous (fun G : Arch m K => (Matrix.of (G v)).det) :=
    (show Continuous (fun G : Arch m K => Matrix.of (G v)) from continuous_apply v).matrix_det
  exact (isOpen_ne_fun hc continuous_const).measurableSet

theorem modulus_measurable : Measurable (modulus (m:=m) (K:=K)) := by
  unfold modulus
  apply Finset.measurable_prod
  intro v _
  have hc : Continuous (fun G : Arch m K => (Matrix.of (G v)).det) :=
    (show Continuous (fun G : Arch m K => Matrix.of (G v)) from continuous_apply v).matrix_det
  exact hc.measurable.norm.pow_const _

theorem modulus_pos {G : Arch m K} (hG : CubicWeilUnfold.Regular G) : 0 < modulus G :=
  Finset.prod_pos (fun v _ => pow_pos (norm_pos_iff.mpr (hG v)) _)

theorem window_measurable (A : Ideals m K) (r : ℝ) : MeasurableSet (window A r) :=
  measurableSet_Ico.preimage (measurable_const.mul modulus_measurable).log

theorem D₂_measurable (H : Family₂ K) (hH : ∀ q, MeasurableSet (H q)) (i : QuarticAdelicClass K) :
    MeasurableSet (D₂ H i) := by
  have h := (projectiveTwo_gauge (K:=K)).measurable
  exact regular_measurable.inter ((domain_measurable.preimage h.fst).inter ((hH i).preimage h.snd))

theorem D₃_measurable (F : Family₃ K) (hF : ∀ q, MeasurableSet (F q)) (q : CubicAdelicClass K) :
    MeasurableSet (D₃ F q) := by
  have h := (projectiveThree_gauge (K:=K)).measurable
  exact regular_measurable.inter ((domain_measurable.preimage h.fst).inter ((hF q).preimage h.snd))

theorem src_measurable (F : Family₃ K) (hF : ∀ q, MeasurableSet (F q)) (a : Src K) :
    MeasurableSet (src F a) :=
  (MeasurableSet.const _).inter (D₃_measurable F hF a.1.1)

def scaleArch (z : CubicWeilUnit.Space K) (G : Arch m K) : Arch m K :=
  fun v i j => z v * G v i j

theorem modulus_scaleArch (z : CubicWeilUnit.Space K) (G : Arch m K) :
    modulus (scaleArch z G) = modulus G * (∏ v, ‖z v‖ ^ v.mult)^m := by
  have he (v : InfinitePlace K) : Matrix.of (scaleArch z G v) = z v • Matrix.of (G v) := rfl
  unfold modulus
  rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  rw [he,Matrix.det_smul,Fintype.card_fin,norm_mul,norm_pow,mul_pow,← pow_mul,← pow_mul,
    Nat.mul_comm,mul_comm]

theorem log_scaleArch (A : Ideals m K) {r : ℝ} (hr : 0 < r)
    {z : CubicWeilUnit.Space K} (hz : CubicWeilUnit.Regular z) (G : Arch m K)
    (hG : CubicWeilUnfold.Regular (scaleArch z G)) :
    Real.log (r * (∏ i, norm (A i)) * modulus (scaleArch z G)) =
      Real.log (r * (∏ i, norm (A i)) * modulus G) + m * logNorm z := by
  have h : 0 < r * (∏ i, norm (A i)) * modulus (scaleArch z G) :=
    mul_pos (mul_pos hr (Finset.prod_pos fun _ _ => CubicWeilFinite.norm_pos _)) (modulus_pos hG)
  rw [modulus_scaleArch,← mul_assoc] at h ⊢
  have hn := mul_ne_zero_iff.mp h.ne'
  rw [Real.log_mul hn.1 hn.2,Real.log_pow,
    Real.log_prod (fun v _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (hz v)))]
  simp only [Real.log_pow,logNorm,localLog]


private theorem slice_measure {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (σ : CubicWeilUnit.Space K × X → Arch m K)
    (hσ : MeasurePreserving σ ((archCentral K).prod μ) (archGauge K m))
    (he : ∀ z x, σ (z,x) = scaleArch z (σ (1,x)))
    (Q : Set X) (hQ : MeasurableSet Q) (D : Set (Arch m K)) (hD : MeasurableSet D)
    (hd : ∀ z x, CubicWeilUnit.Regular z → CubicWeilUnfold.Regular (σ (z,x)) →
      (σ (z,x) ∈ D ↔ z ∈ domain K ∧ x ∈ Q))
    (i : Fin m) (A : Ideals m K) {r : ℝ} (hr : 0 < r) :
    archGauge K m (D ∩ window A r) = (mass K / (m:ℝ≥0∞)) * μ Q := by
  let a := fun x => Real.log (r * (∏ j, norm (A j)) * modulus (σ (1,x)))
  have ha : Measurable a := (measurable_const.mul
    (modulus_measurable.comp (hσ.measurable.comp measurable_prodMk_left))).log
  have hh := project_slice (K:=K) μ m (Fin.pos i) ha
  have h₁ : ∀ᵐ w ∂(archCentral K).prod μ, CubicWeilUnfold.Regular (σ w) := by
    filter_upwards [hσ.quasiMeasurePreserving.ae (arch_regular m i)] with w hw
    exact fun v => (hw v).1
  have h₂ : σ ⁻¹' (D ∩ window A r) =ᵐ[(archCentral K).prod μ] Prod.snd ⁻¹' Q ∩ slice K m a := by
    filter_upwards [h₁,Measure.quasiMeasurePreserving_fst.ae central_nonzero] with w hw hz
    obtain ⟨z,x⟩ := w
    apply propext
    rw [mem_preimage,mem_inter_iff,hd z x hz hw]
    change (z ∈ domain K ∧ x ∈ Q) ∧ Real.log (r * (∏ j, norm (A j)) * modulus (σ (z,x))) ∈
      Ico 0 1 ↔ _
    have hx : CubicWeilUnfold.Regular (scaleArch z (σ (1,x))) := by rw [← he]; exact hw
    rw [he,log_scaleArch A hr (z:=z) hz _ hx]
    change (z ∈ domain K ∧ x ∈ Q) ∧ a x + m * logNorm z ∈ Ico 0 1 ↔
      x ∈ Q ∧ z ∈ domain K ∧ a x + m * logNorm z ∈ Ico 0 1
    tauto
  rw [← hσ.measure_preimage (hD.inter (window_measurable A r)).nullMeasurableSet,measure_congr h₂,
    ← Measure.restrict_apply (measurable_snd hQ),hh.measure_preimage hQ.nullMeasurableSet,
    Measure.smul_apply,smul_eq_mul]

local instance two_sigma (v : InfinitePlace K) :
    SigmaFinite (QuarticPGLChart.weight (mixedPlaceVolume v) v.mult) :=
  SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)

local instance three_sigma (v : InfinitePlace K) :
    SigmaFinite (CubicArchHaar.weight (mixedPlaceVolume v) v.mult) :=
  SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)

theorem measure_D₂_window (H : Family₂ K) (hH : ∀ i, MeasurableSet (H i))
    (i : QuarticAdelicClass K) (A : Ideals 2 K) {r : ℝ} (hr : 0 < r) :
    ((2:ℝ≥0∞)^nrComplexPlaces K)^3 * archGauge K 2 (D₂ H i ∩ window A r) =
      (mass K / 2) * quarticWeilArchGauge K (H i) := by
  let μ := QuarticPGLChart.archWeight (K:=K) mixedPlaceVolume
  let : SigmaFinite μ := by unfold μ QuarticPGLChart.archWeight; infer_instance
  have he (z : CubicWeilUnit.Space K) (x : QuarticPGLChart.ArchSource K) :
      archInflateTwo (z,x) = scaleArch z (archInflateTwo (1,x)) := by
    funext v j k
    simp [archInflateTwo,scaleArch,inflate]
  have hd (z : CubicWeilUnit.Space K) (x : QuarticPGLChart.ArchSource K)
      (hz : CubicWeilUnit.Regular z) (hx : CubicWeilUnfold.Regular (archInflateTwo (z,x))) :
      archInflateTwo (z,x) ∈ D₂ H i ↔ z ∈ domain K ∧ x ∈ QuarticPGLChart.archChart ⁻¹' H i := by
    have hh : archSplitTwo (archInflateTwo (z,x)) = (z,x) :=
      Prod.ext (funext fun v => congrArg Prod.fst (splitTwo_inflate (z v) (hz v) (x v)))
        (funext fun v => congrArg Prod.snd (splitTwo_inflate (z v) (hz v) (x v)))
    rw [D₂,mem_ofPred_eq,and_iff_right hx,projectiveTwo,hh]
    rfl
  rw [slice_measure μ _ arch_two_gauge he _ ((hH i).preimage QuarticPGLChart.archChart_measurable)
    _ (D₂_measurable H hH i) hd 1 A hr,quarticWeilArchGauge_eq,Measure.smul_apply,smul_eq_mul,
    quarticWeilArchMixed,Measure.map_apply QuarticPGLChart.archChart_measurable (hH i),Nat.cast_ofNat,
    mul_left_comm]

theorem measure_D₃_window (H : Family₃ K) (hH : ∀ i, MeasurableSet (H i))
    (i : CubicAdelicClass K) (A : Ideals 3 K) {r : ℝ} (hr : 0 < r) :
    ((2:ℝ≥0∞)^nrComplexPlaces K)^8 * archGauge K 3 (D₃ H i ∩ window A r) =
      (mass K / 3) * CubicArchHaar.weilGauge K (H i) := by
  let μ := CubicArchHaar.archWeight (K:=K) mixedPlaceVolume
  let : SigmaFinite μ := by unfold μ CubicArchHaar.archWeight; infer_instance
  have he (z : CubicWeilUnit.Space K) (x : CubicArchHaar.ArchSource K) :
      archInflateThree (z,x) = scaleArch z (archInflateThree (1,x)) := by
    funext v j k
    simp [archInflateThree,scaleArch,inflate]
  have hd (z : CubicWeilUnit.Space K) (x : CubicArchHaar.ArchSource K)
      (hz : CubicWeilUnit.Regular z) (hx : CubicWeilUnfold.Regular (archInflateThree (z,x))) :
      archInflateThree (z,x) ∈ D₃ H i ↔ z ∈ domain K ∧ x ∈ CubicArchHaar.archChart ⁻¹' H i := by
    have hh : archSplitThree (archInflateThree (z,x)) = (z,x) :=
      Prod.ext (funext fun v => congrArg Prod.fst (splitThree_inflate (z v) (hz v) (x v)))
        (funext fun v => congrArg Prod.snd (splitThree_inflate (z v) (hz v) (x v)))
    rw [D₃,mem_ofPred_eq,and_iff_right hx,projectiveThree,hh]
    rfl
  rw [slice_measure μ _ arch_three_gauge he _ ((hH i).preimage CubicArchHaar.archChart_measurable)
    _ (D₃_measurable H hH i) hd 1 A hr,CubicArchHaar.weilGauge_eq,Measure.smul_apply,smul_eq_mul,
    CubicArchHaar.mixedMeasure,Measure.map_apply CubicArchHaar.archChart_measurable (hH i),Nat.cast_ofNat,
    mul_left_comm]


private theorem sum_window {Q : Type} (μ : Measure (Arch m K)) (D : Q → Set (Arch m K))
    (B : Q → Cl K → Ideals m K) (r : ℝ) (c a : ℝ≥0∞) (M : Q → ℝ≥0∞)
    (he : ∀ q d, c * μ (D q ∩ window (B q d) r) = a * M q) :
    c * (∑' p : Q × Cl K, μ (D p.1 ∩ window (B p.1 p.2) r)) =
      Nat.card (Cl K) * (a * ∑' q, M q) := by
  let : Fintype (Cl K) := Fintype.ofFinite _
  rw [← ENNReal.tsum_mul_left,ENNReal.tsum_prod']
  simp_rw [he,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,Nat.card_eq_fintype_card]

theorem sum_D₂_window (H : Family₂ K) (hH : ∀ i, MeasurableSet (H i)) {r : ℝ} (hr : 0 < r) :
    ((2:ℝ≥0∞)^nrComplexPlaces K)^3 * (∑' p : QuarticAdelicClass K × Cl K,
      archGauge K 2 (D₂ H p.1 ∩ window (tuple₂ p.1 p.2) r)) =
      Nat.card (Cl K) * ((mass K / 2) * ∑' i, quarticWeilArchGauge K (H i)) :=
  sum_window (archGauge K 2) (D₂ H) tuple₂ r _ _ (fun i => quarticWeilArchGauge K (H i))
    (fun i d => measure_D₂_window H hH i (tuple₂ i d) hr)

theorem sum_D₃_window (F : Family₃ K) (hF : ∀ q, MeasurableSet (F q)) {r : ℝ} (hr : 0 < r) :
    ((2:ℝ≥0∞)^nrComplexPlaces K)^8 * (∑' p : CubicAdelicClass K × Cl K,
      archGauge K 3 (D₃ F p.1 ∩ window (tuple₃ p.1 p.2) r)) =
      Nat.card (Cl K) * ((mass K / 3) * ∑' q, CubicArchHaar.weilGauge K (F q)) :=
  sum_window (archGauge K 3) (D₃ F) tuple₃ r _ _ (fun q => CubicArchHaar.weilGauge K (F q))
    (fun q d => measure_D₃_window F hF q (tuple₃ q d) hr)

end SelmerRank.CubicWeilUnfold
