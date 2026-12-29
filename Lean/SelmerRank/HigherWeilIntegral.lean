import SelmerRank.HigherWeilExact
import SelmerRank.HigherWeilFibre

/-! The integral over the first column for one marked ideal. The
Jacobian from dilation cancels the residual determinant, leaving the
row volume and a constant depending only on the first ideal. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilFinite (IdealUnit first norm_pos Ideals)
open SelmerRank.CubicWeilArch (archGauge)
open SelmerRank.CubicWeilUnfold (Arch modulus modulus_pos modulus_measurable window window_measurable covol)
open SelmerRank.QuarticArchChart
open SelmerRank.QuarticPoint SelmerRank.CubicPoint
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.HigherWeilUnfold
open HigherWeilClasses HigherWeilMarked HigherWeilFinite

variable {n : ℕ} [NeZero n] {K : Type} [Field K] [NumberField K]
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

omit [NeZero n] in
theorem dilation_power (n : ℕ) (d : ℝ) (hd : 0 < d) :
    dilation (n+1) K d ^ ((n+1) * Module.finrank ℚ K) = d⁻¹ := by
  have h : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
  rw [dilation, ← Real.rpow_mul_natCast (inv_nonneg.mpr hd.le), Nat.cast_mul,
    one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]

omit [NeZero n] in
theorem column_mass (d : ℝ) (hd : 0 < d) {B : Set (Coordinates (n+1) K)} (hB : MeasurableSet B) :
    archVectorHaar mixedPlaceVolume (n+1) ((fun x : Column n K => dilation (n+1) K d • coordinates x) ⁻¹' B) =
      ENNReal.ofReal d * volume B := by
  have hp : 0 < dilation (n+1) K d := Real.rpow_pos_of_pos (inv_pos.mpr hd) _
  have he := Measure.map_addHaar_smul (volume : Measure (Coordinates (n+1) K)) hp.ne'
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,dilation_power (K:=K) n d hd,
    inv_inv,abs_of_pos hd] at he
  have hm : Measurable (fun x : Column n K => dilation (n+1) K d • coordinates x) :=
    (measurable_const_smul (dilation (n+1) K d)).comp (column_preserving (n:=n) (K:=K)).measurable
  rw [← Measure.map_apply hm hB,show (fun x : Column n K => dilation (n+1) K d • coordinates x) = (dilation (n+1) K d • ·) ∘ coordinates from rfl,
    ← Measure.map_map (measurable_const_smul _) column_preserving.measurable,
    column_preserving.map_eq, he, Measure.smul_apply,smul_eq_mul]

theorem join_modulus (w : Fibre n K) (h : ∀ v, (w v).1 0 ≠ 0) :
    modulus (assemble w) = modulus (lower w) := by
  apply Finset.prod_congr rfl
  intro v _
  rw [show (Matrix.of (assemble w v)).det = (Matrix.of (lower w v)).det from
    HigherWeilArch.join_det _ (h v) (w v).2]

omit [NumberField K] in
theorem join_image (w : Fibre n K) :
    image (assemble w) (e₁ K) = (fun v => (w v).1) := by
  funext v i
  simp [image,e₁,Matrix.mulVec,dotProduct,Pi.single_apply,assemble,HigherWeilArch.join_first]

theorem join_factor (I : IdealUnit K) (L : Ideals n K) (w : Fibre n K) (h : ∀ v, (w v).1 0 ≠ 0) :
    weight (split I L) (assemble w) =
      (CubicWeilFinite.norm I * ∏ i, CubicWeilFinite.norm (L i)) * covol K ^ (n+1) * modulus (lower w) := by
  rw [weight,finiteNorm,Fin.prod_univ_succ,split_zero,join_modulus w h]
  simp only [split_succ]

theorem join_window (I : IdealUnit K) (L : Ideals n K) (w : Fibre n K) (h : ∀ v, (w v).1 0 ≠ 0) :
    assemble w ∈ window (split I L) 1 ↔ lower w ∈ window L (CubicWeilFinite.norm I) := by
  simp only [window,mem_ofPred_eq,one_mul,Fin.prod_univ_succ,split_zero,split_succ,join_modulus w h]

def sliceTest (B : Set (Coordinates (n+1) K)) (b : Dst n K)
    (p : Column n K × (Row n K × Arch n K)) : ℝ≥0∞ :=
  let I := first b.1
  let L := A b.2
  let G := p.2.2
  let d := (CubicWeilFinite.norm I * ∏ i, CubicWeilFinite.norm (L i)) * covol K ^ (n+1) * modulus G
  (rowDomain I L).indicator (fun _ => 1) (unpackRow p.2.1) *
    (D b.2 ∩ window L (CubicWeilFinite.norm I)).indicator (fun _ => 1) G *
    B.indicator (fun _ => 1) (dilation (n+1) K d • coordinates p.1)

omit [NeZero n] in
theorem sliceTest_measurable (b : Dst n K)
    {B : Set (Coordinates (n+1) K)} (hB : MeasurableSet B) :
    Measurable (sliceTest B b) := by
  let I := first b.1
  let L := A b.2
  have hr : Measurable (fun p : Column n K × (Row n K × Arch n K) =>
      (rowDomain I L).indicator (fun _ => (1:ℝ≥0∞)) (unpackRow p.2.1)) := (measurable_const.indicator (rowDomain_measurable I L)).comp
    (row_preserving.measurable.comp (measurable_fst.comp measurable_snd))
  have hd : Measurable (fun p : Column n K × (Row n K × Arch n K) =>
      (D b.2 ∩ window L (CubicWeilFinite.norm I)).indicator (fun _ => (1:ℝ≥0∞)) p.2.2) :=
    (measurable_const.indicator ((D_measurable b.2).inter
    (window_measurable L (CubicWeilFinite.norm I)))).comp (measurable_snd.comp measurable_snd)
  have h : Measurable (fun G : Arch n K => dilation (n+1) K
      ((CubicWeilFinite.norm I * ∏ i, CubicWeilFinite.norm (L i)) * covol K ^ (n+1) * modulus G)) :=
    (Real.continuous_rpow_const (by positivity)).measurable.comp
      (measurable_const.mul modulus_measurable).inv
  exact (hr.mul hd).mul ((measurable_const.indicator hB).comp
    ((h.comp (measurable_snd.comp measurable_snd)).smul
      (column_preserving.measurable.comp measurable_fst)))

theorem test_on_pack (b : Dst n K) (B : Set (Coordinates (n+1) K)) :
    ∀ᵐ p ∂((archVectorHaar mixedPlaceVolume (n+1)).prod
        ((archVectorHaar mixedPlaceVolume n).prod (lowerMeasure n K))),
      (dst b).indicator (test B (target b) (e₁ K)) (assemble (pack p)) =
        sliceTest B b p := by
  filter_upwards [pack_preserving.quasiMeasurePreserving.ae (dst_join b),
    pack_preserving.quasiMeasurePreserving.ae (first_ae (n:=n) (K:=K))] with p hp hw
  let I := first b.1
  let L := A b.2
  have he : assemble (pack p) ∈ dst b ↔
      unpackRow p.2.1 ∈ rowDomain I L ∧ p.2.2 ∈ D b.2 := hp
  have hw' : assemble (pack p) ∈ window (target b) 1 ↔
      p.2.2 ∈ window L (CubicWeilFinite.norm I) := join_window I L _ hw
  have hpos : position (target b) (e₁ K) (assemble (pack p)) =
      dilation (n+1) K ((CubicWeilFinite.norm I * ∏ i, CubicWeilFinite.norm (L i)) *
        covol K ^ (n+1) * modulus p.2.2) • coordinates p.1 := by
    rw [position,show target b = split I L from rfl,join_factor I L _ hw,join_image]
    rfl
  simp only [test,indicator,mem_inter_iff,mem_preimage,he,hw',hpos,sliceTest]
  by_cases hr : unpackRow p.2.1 ∈ rowDomain I L
  · by_cases hg : p.2.2 ∈ D b.2
    · by_cases hs : p.2.2 ∈ window L (CubicWeilFinite.norm I)
      · simp [I,L,hr,hg,hs]
      · simp [I,L,hr,hg,hs]
    · simp [I,L,hr,hg]
  · simp [I,L,hr]

omit [NeZero n] in
theorem slice_column (b : Dst n K) {B : Set (Coordinates (n+1) K)} (hB : MeasurableSet B)
    (u : Row n K) (G : Arch n K) :
    let I := first b.1
    let L := A b.2
    let d := (CubicWeilFinite.norm I * ∏ i, CubicWeilFinite.norm (L i)) * covol K ^ (n+1) * modulus G
    (∫⁻ x, sliceTest B b (x,u,G) ∂archVectorHaar mixedPlaceVolume (n+1)) =
      (rowDomain I L).indicator (fun _ => 1) (unpackRow u) *
        (D b.2 ∩ window L (CubicWeilFinite.norm I)).indicator (fun _ => 1) G *
        (ENNReal.ofReal d * volume B) := by
  intro I L d
  by_cases hg : G ∈ D b.2
  · have hI := norm_pos I
    have hc : 0 < covol K := integerLattice_covolume_pos
    have hL : 0 < ∏ i, CubicWeilFinite.norm (L i) := Finset.prod_pos fun _ _ => norm_pos _
    have hp : 0 < d := mul_pos (by positivity) (modulus_pos (D_regular _ hg))
    have hm : Measurable (fun x : Column n K => dilation (n+1) K d • coordinates x) :=
      (measurable_const_smul (dilation (n+1) K d)).comp (column_preserving (n:=n) (K:=K)).measurable
    let c := (rowDomain I L).indicator (fun _ => (1:ℝ≥0∞)) (unpackRow u) *
      (D b.2 ∩ window L (CubicWeilFinite.norm I)).indicator (fun _ => 1) G
    change (∫⁻ x, c * B.indicator (fun _ => 1) (dilation (n+1) K d • coordinates x) ∂archVectorHaar mixedPlaceVolume (n+1)) = _
    rw [lintegral_const_mul c (show Measurable (fun x => B.indicator (fun _ => (1:ℝ≥0∞))
      (dilation (n+1) K d • coordinates x)) from (measurable_const.indicator hB).comp hm),
      lintegral_indicator_const_comp hm hB,one_mul,column_mass d hp hB]
  · have he : G ∉ D b.2 ∩ window L (CubicWeilFinite.norm I) := fun h => hg h.1
    simp [sliceTest,I,L,he]

omit [NeZero n] in
theorem slice_row (b : Dst n K) {B : Set (Coordinates (n+1) K)} (hB : MeasurableSet B)
    (G : Arch n K) :
    let I := first b.1
    let L := A b.2
    let d := (CubicWeilFinite.norm I * ∏ i, CubicWeilFinite.norm (L i)) * covol K ^ (n+1) * modulus G
    (∫⁻ u, ∫⁻ x, sliceTest B b (x,u,G) ∂archVectorHaar mixedPlaceVolume (n+1)
      ∂archVectorHaar mixedPlaceVolume n) =
      volume (rowDomain I L) * ((D b.2 ∩ window L (CubicWeilFinite.norm I)).indicator
        (fun _ => 1) G * (ENNReal.ofReal d * volume B)) := by
  intro I L d
  simp_rw [slice_column b hB, mul_assoc]
  have hm : Measurable (fun u : Row n K =>
      (rowDomain I L).indicator (fun _ => (1:ℝ≥0∞)) (unpackRow u)) :=
    (measurable_const.indicator (rowDomain_measurable I L)).comp row_preserving.measurable
  rw [lintegral_mul_const _ hm, lintegral_indicator_const_comp row_preserving.measurable
    (rowDomain_measurable I L),one_mul,← Measure.map_apply row_preserving.measurable
    (rowDomain_measurable I L),row_preserving.map_eq]
  unfold d I L
  simp only [mul_assoc]

theorem slice_integral (b : Dst n K)
    {B : Set (Coordinates (n+1) K)} (hB : MeasurableSet B) :
    let I := first b.1
    let L := A b.2
    (∫⁻ G in dst b, test B (target b) (e₁ K) G ∂archGauge K (n+1)) =
      ENNReal.ofReal (covol K ^ (2*n+1)) * ENNReal.ofReal (CubicWeilFinite.norm I ^ (n+1)) *
        volume B * archGauge K n (D b.2 ∩ window L (CubicWeilFinite.norm I)) := by
  intro I L
  let μ := archVectorHaar (K:=K) mixedPlaceVolume (n+1)
  let ν := archVectorHaar (K:=K) mixedPlaceVolume n
  let ρ := lowerMeasure n K
  let (v : InfinitePlace K) : SigmaFinite (CubicWeilArch.gauge n v.mult (mixedPlaceVolume v)) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  let : SigmaFinite (archGauge K n) := by unfold archGauge; infer_instance
  let : SigmaFinite ρ := SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  let : SigmaFinite μ := by unfold μ archVectorHaar QuarticArchChart.vector; infer_instance
  let : SigmaFinite ν := by unfold ν archVectorHaar QuarticArchChart.vector; infer_instance
  have hm := (test_measurable hB (target b) (e₁ K)).indicator (dst_measurable b)
  have hm' := sliceTest_measurable b hB
  have h := ((HigherWeilArch.arch_join (n:=n)).comp pack_preserving).lintegral_comp hm
  rw [← lintegral_indicator (dst_measurable b),← h]
  have he := lintegral_congr_ae (test_on_pack b B)
  refine he.trans ?_
  rw [lintegral_prod_symm _ hm'.aemeasurable,
    lintegral_prod_symm _ hm'.lintegral_prod_left'.aemeasurable]
  rw [lowerMeasure,lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (fun G : Arch n K => ENNReal.ofReal (modulus G)⁻¹) from modulus_measurable.inv.ennreal_ofReal)
    hm'.lintegral_prod_left'.lintegral_prod_left']
  simp_rw [Pi.mul_apply,slice_row b hB]
  let S := D b.2 ∩ window L (CubicWeilFinite.norm I)
  have hS := (D_measurable b.2).inter (window_measurable L (CubicWeilFinite.norm I))
  rw [← lintegral_indicator_const hS]
  apply lintegral_congr
  intro G
  change _ * (volume (rowDomain I L) * (S.indicator (fun _ => 1) G * _)) = S.indicator _ G
  by_cases hg : G ∈ S
  · have hp := modulus_pos (D_regular _ hg.1)
    simp only [indicator_of_mem hg,one_mul]
    rw [mul_left_comm, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * volume B) (rowDomain_cancel I L hp)
  · simp only [indicator_of_notMem hg,zero_mul,mul_zero]

end SelmerRank.HigherWeilUnfold
