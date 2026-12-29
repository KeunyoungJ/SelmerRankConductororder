import SelmerRank.CubicWeilCoordinates
import SelmerRank.CubicWeilFibre

/-! The integral over the first column for one marked ideal. The
Jacobian from dilation cancels the residual determinant, leaving the
row volume and a constant depending only on the first ideal. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilFinite SelmerRank.CubicWeilArch SelmerRank.QuarticArchChart
open SelmerRank.QuarticPoint SelmerRank.CubicPoint
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.CubicWeilUnfold

variable {K : Type} [Field K] [NumberField K]
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

theorem dilation_power (d : ℝ) (hd : 0 < d) :
    dilation K d ^ (3 * Module.finrank ℚ K) = d⁻¹ := by
  have h : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
  rw [dilation, ← Real.rpow_mul_natCast (inv_nonneg.mpr hd.le), Nat.cast_mul,
    Nat.cast_ofNat, one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]

theorem column_mass (d : ℝ) (hd : 0 < d) {B : Set (Coordinates K)} (hB : MeasurableSet B) :
    archVectorHaar mixedPlaceVolume 3 ((fun x : Column K => dilation K d • coordinates x) ⁻¹' B) =
      ENNReal.ofReal d * volume B := by
  have hp : 0 < dilation K d := Real.rpow_pos_of_pos (inv_pos.mpr hd) _
  have he := Measure.map_addHaar_smul (volume : Measure (Coordinates K)) hp.ne'
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,dilation_power (K:=K) d hd,
    inv_inv,abs_of_pos hd] at he
  have hm : Measurable (fun x : Column K => dilation K d • coordinates x) :=
    (measurable_const_smul (dilation K d)).comp (column_preserving (K:=K)).measurable
  rw [← Measure.map_apply hm hB,show (fun x : Column K => dilation K d • coordinates x) = (dilation K d • ·) ∘ coordinates from rfl,
    ← Measure.map_map (measurable_const_smul _) column_preserving.measurable,
    column_preserving.map_eq, he, Measure.smul_apply,smul_eq_mul]

theorem join_modulus (w : Fibre K) (h : ∀ v, (w v).1 0 ≠ 0) :
    modulus (assemble w) = modulus (lower w) := by
  apply Finset.prod_congr rfl
  intro v _
  rw [show (Matrix.of (assemble w v)).det = (Matrix.of (lower w v)).det from
    join_det _ (h v) (w v).2]

omit [NumberField K] in
theorem join_image (w : Fibre K) :
    image (assemble w) (e₁ K) = (fun v => (w v).1) := by
  funext v i
  simp [image,e₁,Matrix.mulVec,dotProduct,Pi.single_apply,assemble,join_first]

theorem join_factor (I : IdealUnit K) (L : Lower K) (w : Fibre K) (h : ∀ v, (w v).1 0 ≠ 0) :
    weight (split I L) (assemble w) =
      (CubicWeilFinite.norm I * ∏ i, CubicWeilFinite.norm (L i)) * covol K ^ 3 * modulus (lower w) := by
  rw [weight,finiteNorm,Fin.prod_univ_succ,split_zero,join_modulus w h]
  simp only [split_succ]

theorem join_window (I : IdealUnit K) (L : Lower K) (w : Fibre K) (h : ∀ v, (w v).1 0 ≠ 0) :
    assemble w ∈ window (split I L) 1 ↔ lower w ∈ window L (CubicWeilFinite.norm I) := by
  simp only [window,mem_ofPred_eq,one_mul,Fin.prod_univ_succ,split_zero,split_succ,join_modulus w h]

def sliceTest (B : Set (Coordinates K)) (H : Family₂ K) (b : Dst K)
    (p : Column K × (Row K × Arch 2 K)) : ℝ≥0∞ :=
  let I := first b.1
  let L := tuple₂ b.2.1 b.2.2
  let G := p.2.2
  let d := (CubicWeilFinite.norm I * ∏ i, CubicWeilFinite.norm (L i)) * covol K ^ 3 * modulus G
  (rowDomain I L).indicator (fun _ => 1) (unpackRow p.2.1) *
    (D₂ H b.2.1 ∩ window L (CubicWeilFinite.norm I)).indicator (fun _ => 1) G *
    B.indicator (fun _ => 1) (dilation K d • coordinates p.1)

theorem sliceTest_measurable (H : Family₂ K) (hH : ∀ i, MeasurableSet (H i)) (b : Dst K)
    {B : Set (Coordinates K)} (hB : MeasurableSet B) :
    Measurable (sliceTest B H b) := by
  let I := first b.1
  let L := tuple₂ b.2.1 b.2.2
  have hr : Measurable (fun p : Column K × (Row K × Arch 2 K) =>
      (rowDomain I L).indicator (fun _ => (1:ℝ≥0∞)) (unpackRow p.2.1)) := (measurable_const.indicator (rowDomain_measurable I L)).comp
    (row_preserving.measurable.comp (measurable_fst.comp measurable_snd))
  have hd : Measurable (fun p : Column K × (Row K × Arch 2 K) =>
      (D₂ H b.2.1 ∩ window L (CubicWeilFinite.norm I)).indicator (fun _ => (1:ℝ≥0∞)) p.2.2) :=
    (measurable_const.indicator ((D₂_measurable H hH b.2.1).inter
    (window_measurable L (CubicWeilFinite.norm I)))).comp (measurable_snd.comp measurable_snd)
  have h : Measurable (fun G : Arch 2 K => dilation K
      ((CubicWeilFinite.norm I * ∏ i, CubicWeilFinite.norm (L i)) * covol K ^ 3 * modulus G)) :=
    (Real.continuous_rpow_const (by positivity)).measurable.comp
      (measurable_const.mul modulus_measurable).inv
  exact (hr.mul hd).mul ((measurable_const.indicator hB).comp
    ((h.comp (measurable_snd.comp measurable_snd)).smul
      (column_preserving.measurable.comp measurable_fst)))

theorem test_on_pack (H : Family₂ K) (b : Dst K) (B : Set (Coordinates K)) :
    ∀ᵐ p ∂((archVectorHaar mixedPlaceVolume 3).prod
        ((archVectorHaar mixedPlaceVolume 2).prod (lowerMeasure K))),
      (dst H b).indicator (test B (target b) (e₁ K)) (assemble (pack p)) =
        sliceTest B H b p := by
  filter_upwards [pack_preserving.quasiMeasurePreserving.ae (dst_join H b),
    pack_preserving.quasiMeasurePreserving.ae (first_ae (K:=K))] with p hp hw
  let I := first b.1
  let L := tuple₂ b.2.1 b.2.2
  have he : assemble (pack p) ∈ dst H b ↔
      unpackRow p.2.1 ∈ rowDomain I L ∧ p.2.2 ∈ D₂ H b.2.1 := hp
  have hw' : assemble (pack p) ∈ window (target b) 1 ↔
      p.2.2 ∈ window L (CubicWeilFinite.norm I) := join_window I L _ hw
  have hpos : position (target b) (e₁ K) (assemble (pack p)) =
      dilation K ((CubicWeilFinite.norm I * ∏ i, CubicWeilFinite.norm (L i)) *
        covol K ^ 3 * modulus p.2.2) • coordinates p.1 := by
    rw [position,show target b = split I L from rfl,join_factor I L _ hw,join_image]
    rfl
  simp only [test,indicator,mem_inter_iff,mem_preimage,he,hw',hpos,sliceTest]
  by_cases hr : unpackRow p.2.1 ∈ rowDomain I L
  · by_cases hg : p.2.2 ∈ D₂ H b.2.1
    · by_cases hs : p.2.2 ∈ window L (CubicWeilFinite.norm I)
      · simp [I,L,hr,hg,hs]
      · simp [I,L,hr,hg,hs]
    · simp [I,L,hr,hg]
  · simp [I,L,hr]

theorem slice_column (H : Family₂ K) (b : Dst K) {B : Set (Coordinates K)} (hB : MeasurableSet B)
    (u : Row K) (G : Arch 2 K) :
    let I := first b.1
    let L := tuple₂ b.2.1 b.2.2
    let d := (CubicWeilFinite.norm I * ∏ i, CubicWeilFinite.norm (L i)) * covol K ^ 3 * modulus G
    (∫⁻ x, sliceTest B H b (x,u,G) ∂archVectorHaar mixedPlaceVolume 3) =
      (rowDomain I L).indicator (fun _ => 1) (unpackRow u) *
        (D₂ H b.2.1 ∩ window L (CubicWeilFinite.norm I)).indicator (fun _ => 1) G *
        (ENNReal.ofReal d * volume B) := by
  intro I L d
  by_cases hg : G ∈ D₂ H b.2.1
  · have hI := norm_pos I
    have hc : 0 < covol K := integerLattice_covolume_pos
    have hL : 0 < ∏ i, CubicWeilFinite.norm (L i) := Finset.prod_pos fun _ _ => norm_pos _
    have hp : 0 < d := mul_pos (by positivity) (modulus_pos hg.1)
    have hm : Measurable (fun x : Column K => dilation K d • coordinates x) :=
      (measurable_const_smul (dilation K d)).comp (column_preserving (K:=K)).measurable
    let c := (rowDomain I L).indicator (fun _ => (1:ℝ≥0∞)) (unpackRow u) *
      (D₂ H b.2.1 ∩ window L (CubicWeilFinite.norm I)).indicator (fun _ => 1) G
    change (∫⁻ x, c * B.indicator (fun _ => 1) (dilation K d • coordinates x) ∂archVectorHaar mixedPlaceVolume 3) = _
    rw [lintegral_const_mul c (show Measurable (fun x => B.indicator (fun _ => (1:ℝ≥0∞))
      (dilation K d • coordinates x)) from (measurable_const.indicator hB).comp hm),
      lintegral_indicator_const_comp hm hB,one_mul,column_mass d hp hB]
  · have he : G ∉ D₂ H b.2.1 ∩ window L (CubicWeilFinite.norm I) := fun h => hg h.1
    simp [sliceTest,I,L,he]

theorem slice_row (H : Family₂ K) (b : Dst K) {B : Set (Coordinates K)} (hB : MeasurableSet B)
    (G : Arch 2 K) :
    let I := first b.1
    let L := tuple₂ b.2.1 b.2.2
    let d := (CubicWeilFinite.norm I * ∏ i, CubicWeilFinite.norm (L i)) * covol K ^ 3 * modulus G
    (∫⁻ u, ∫⁻ x, sliceTest B H b (x,u,G) ∂archVectorHaar mixedPlaceVolume 3
      ∂archVectorHaar mixedPlaceVolume 2) =
      volume (rowDomain I L) * ((D₂ H b.2.1 ∩ window L (CubicWeilFinite.norm I)).indicator
        (fun _ => 1) G * (ENNReal.ofReal d * volume B)) := by
  intro I L d
  simp_rw [slice_column H b hB, mul_assoc]
  have hm : Measurable (fun u : Row K =>
      (rowDomain I L).indicator (fun _ => (1:ℝ≥0∞)) (unpackRow u)) :=
    (measurable_const.indicator (rowDomain_measurable I L)).comp row_preserving.measurable
  rw [lintegral_mul_const _ hm, lintegral_indicator_const_comp row_preserving.measurable
    (rowDomain_measurable I L),one_mul,← Measure.map_apply row_preserving.measurable
    (rowDomain_measurable I L),row_preserving.map_eq]
  unfold d I L
  simp only [mul_assoc]

theorem slice_integral (H : Family₂ K) (hH : ∀ i, MeasurableSet (H i)) (b : Dst K)
    {B : Set (Coordinates K)} (hB : MeasurableSet B) :
    let I := first b.1
    let L := tuple₂ b.2.1 b.2.2
    (∫⁻ G in dst H b, test B (target b) (e₁ K) G ∂archGauge K 3) =
      ENNReal.ofReal (covol K ^ 5) * ENNReal.ofReal (CubicWeilFinite.norm I ^ 3) *
        volume B * archGauge K 2 (D₂ H b.2.1 ∩ window L (CubicWeilFinite.norm I)) := by
  intro I L
  let μ := archVectorHaar (K:=K) mixedPlaceVolume 3
  let ν := archVectorHaar (K:=K) mixedPlaceVolume 2
  let ρ := lowerMeasure K
  let (v : InfinitePlace K) : SigmaFinite (gauge 2 v.mult (mixedPlaceVolume v)) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  let : SigmaFinite (archGauge K 2) := by unfold archGauge; infer_instance
  let : SigmaFinite ρ := SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  let : SigmaFinite μ := by unfold μ archVectorHaar QuarticArchChart.vector; infer_instance
  let : SigmaFinite ν := by unfold ν archVectorHaar QuarticArchChart.vector; infer_instance
  have hm := (test_measurable hB (target b) (e₁ K)).indicator (dst_measurable H hH b)
  have hm' := sliceTest_measurable H hH b hB
  have h := (arch_join.comp pack_preserving).lintegral_comp hm
  rw [← lintegral_indicator (dst_measurable H hH b),← h]
  have he := lintegral_congr_ae (test_on_pack H b B)
  refine he.trans ?_
  rw [lintegral_prod_symm _ hm'.aemeasurable,
    lintegral_prod_symm _ hm'.lintegral_prod_left'.aemeasurable]
  rw [lowerMeasure,lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (fun G : Arch 2 K => ENNReal.ofReal (modulus G)⁻¹) from modulus_measurable.inv.ennreal_ofReal)
    hm'.lintegral_prod_left'.lintegral_prod_left']
  simp_rw [Pi.mul_apply,slice_row H b hB]
  let S := D₂ H b.2.1 ∩ window L (CubicWeilFinite.norm I)
  have hS := (D₂_measurable H hH b.2.1).inter (window_measurable L (CubicWeilFinite.norm I))
  rw [← lintegral_indicator_const hS]
  apply lintegral_congr
  intro G
  change _ * (volume (rowDomain I L) * (S.indicator (fun _ => 1) G * _)) = S.indicator _ G
  by_cases hg : G ∈ S
  · have hp := modulus_pos hg.1.1
    simp only [indicator_of_mem hg,one_mul]
    rw [mul_left_comm, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * volume B) (rowDomain_cancel I L hp)
  · simp only [indicator_of_notMem hg,zero_mul,mul_zero]

def secondMass (H : Family₂ K) :=
  ∑' i, quarticWeilArchGauge K (H i)

def thirdMass (F : Family₃ K) :=
  ∑' q, CubicArchHaar.weilGauge K (F q)

def markedWeight (K : Type) [Field K] [NumberField K] :=
  ∑' J : IntegralContent K, ENNReal.ofReal (CubicWeilFinite.norm (first J) ^ 3)

def correction (K : Type) [Field K] [NumberField K] := (2:ℝ≥0∞)^nrComplexPlaces K

def classMass (K : Type) [Field K] [NumberField K] :=
  (Nat.card (Cl K) : ℝ≥0∞) * CubicWeilUnit.mass K

def resultMass (H : Family₂ K) :=
  ENNReal.ofReal (covol K ^ 5) * markedWeight K *
    (classMass K * secondMass H / (2 * correction K ^ 3))

theorem dst_sum (H : Family₂ K) (hH : ∀ i, MeasurableSet (H i))
    {B : Set (Coordinates K)} (hB : MeasurableSet B) :
    (∑' b : Dst K, ∫⁻ G in dst H b, test B (target b) (e₁ K) G ∂archGauge K 3) =
      resultMass H * volume B := by
  rw [ENNReal.tsum_prod']
  simp_rw [slice_integral H hH _ hB]
  have he (J : IntegralContent K) :
      (∑' p : QuarticAdelicClass K × Cl K, archGauge K 2
        (D₂ H p.1 ∩ window (tuple₂ p.1 p.2) (CubicWeilFinite.norm (first J)))) =
      classMass K * secondMass H / (2 * correction K ^ 3) := by
    have h := sum_D₂_window H hH (norm_pos (first J))
    have hc : correction K ^ 3 ≠ 0 := by unfold correction; positivity
    have hf : correction K ^ 3 ≠ ⊤ := by unfold correction; finiteness
    apply (ENNReal.eq_div_iff (mul_ne_zero (by norm_num) hc)
      (ENNReal.mul_ne_top (by norm_num) hf)).mpr
    rw [mul_assoc, show correction K ^ 3 * _ = _ from h]
    unfold classMass secondMass
    rw [mul_left_comm 2, ← mul_assoc 2,
      ENNReal.mul_div_cancel (by norm_num) (by finiteness)]
    rw [mul_assoc]
  have hsum (J : IntegralContent K) :
      (∑' p : QuarticAdelicClass K × Cl K, ENNReal.ofReal (covol K ^ 5) *
        ENNReal.ofReal (CubicWeilFinite.norm (first J) ^ 3) * volume B * archGauge K 2
          (D₂ H p.1 ∩ window (tuple₂ p.1 p.2) (CubicWeilFinite.norm (first J)))) =
        ENNReal.ofReal (covol K ^ 5) * ENNReal.ofReal (CubicWeilFinite.norm (first J) ^ 3) *
          volume B * (classMass K * secondMass H / (2 * correction K ^ 3)) := by
    rw [ENNReal.tsum_mul_left,he]
  simp_rw [hsum]
  unfold resultMass markedWeight
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
  ac_rfl

end SelmerRank.CubicWeilUnfold
