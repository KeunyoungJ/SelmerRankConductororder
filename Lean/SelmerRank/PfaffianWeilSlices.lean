import SelmerRank.CubicWeilThree

/-! The two scalar strips of the level-five representation. The second
strip is for det(g). The first can be for det(h) or for the character
det(g)²det(h), since its translation can depend on the second scalar. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option Elab.async false
noncomputable section
open MeasureTheory Set NumberField
open scoped Classical ENNReal NumberField

namespace SelmerRank.PfaffianWeilSlices
open CubicWeilUnfold (classMass)
open CubicWeilUnit (Space mass slice slice_measurable project_slice)
open CubicWeilArch (archCentral)
open CubicWeilFinite (Cl)
attribute [local instance] QuarticPGLChart.completionMeasurable

variable {K : Type} [Field K] [NumberField K]
variable {X : Type} [MeasurableSpace X]

theorem one_strip (μ : Measure X) [SFinite μ] (m : ℕ) (hm : 0 < m)
    {a : X → ℝ} (ha : Measurable a) {D : Set X} (hD : MeasurableSet D) :
    ((archCentral K).prod μ) (slice K m a ∩ Prod.snd ⁻¹' D) = mass K / (m:ℝ≥0∞) * μ D := by
  have h := congrArg (fun ν : Measure X => ν D) (project_slice (K:=K) μ m hm ha).map_eq
  change Measure.map Prod.snd (((archCentral K).prod μ).restrict (slice K m a)) D =
    ((mass K / (m:ℝ≥0∞)) • μ) D at h
  rw [Measure.map_apply measurable_snd hD,Measure.restrict_apply (measurable_snd hD),
    Measure.smul_apply,smul_eq_mul,inter_comm] at h
  exact h

def strips (a : Space K × X → ℝ) (b : X → ℝ) (D : Set X) :
    Set (Space K × Space K × X) :=
  slice K 1 a ∩ Prod.snd ⁻¹' (slice K 5 b ∩ Prod.snd ⁻¹' D)

def torusMeasure (K : Type) [Field K] [NumberField K] (μ : Measure X) :=
  (archCentral K).prod ((archCentral K).prod μ)

theorem strips_measurable {a : Space K × X → ℝ} {b : X → ℝ} {D : Set X}
    (ha : Measurable a) (hb : Measurable b) (hD : MeasurableSet D) :
    MeasurableSet (strips a b D) :=
  (slice_measurable 1 ha).inter (((slice_measurable 5 hb).inter
    (hD.preimage measurable_snd)).preimage measurable_snd)

theorem strips_mass (μ : Measure X) [SFinite μ]
    {a : Space K × X → ℝ} {b : X → ℝ} {D : Set X}
    (ha : Measurable a) (hb : Measurable b) (hD : MeasurableSet D) :
    torusMeasure K μ (strips a b D) = mass K ^ 2 / 5 * μ D := by
  let : SigmaFinite (archCentral K) := CubicWeilUnit.archCentral_sigma K
  have hs := (slice_measurable (K:=K) 5 hb).inter (hD.preimage measurable_snd)
  rw [torusMeasure,strips,one_strip _ 1 (by decide) ha hs,one_strip _ 5 (by decide) hb hD]
  simp only [Nat.cast_one,div_one,Nat.cast_ofNat,pow_two,← mul_assoc,mul_div_assoc]

/-- Each independent idelic scalar contributes an ideal class with its
central strip. Arbitrary measurable shifts can depend on both classes. -/
theorem class_strips_mass (μ : Measure X) [SFinite μ]
    {a : Cl K × Cl K → Space K × X → ℝ} {b : Cl K × Cl K → X → ℝ} {D : Set X}
    (ha : ∀ p, Measurable (a p)) (hb : ∀ p, Measurable (b p)) (hD : MeasurableSet D) :
    (∑' p, torusMeasure K μ (strips (a p) (b p) D)) = classMass K ^ 2 / 5 * μ D := by
  let : Fintype (Cl K) := Fintype.ofFinite _
  simp_rw [fun p => strips_mass μ (ha p) (hb p) hD]
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
    Nat.cast_mul,classMass,Nat.card_eq_fintype_card,mul_pow,pow_two]
  simp only [div_eq_mul_inv,pow_two]
  ac_rfl


section Shear

def band (D : Set X) (f : X → ℝ) (a : ℝ) :=
  D ∩ (fun x => a + f x) ⁻¹' Ico 0 1

def sheared (D : Set X) (f : X → ℝ) : Set (X × X) :=
  {p | p.1 ∈ band D f 0 ∧ p.2 ∈ band D f (2 * f p.1)}

theorem band_measurable {D : Set X} (hD : MeasurableSet D) {f : X → ℝ} (hf : Measurable f) (a : ℝ) :
    MeasurableSet (band D f a) :=
  hD.inter (measurableSet_Ico.preimage (measurable_const.add hf))

theorem sheared_measurable {D : Set X} (hD : MeasurableSet D) {f : X → ℝ} (hf : Measurable f) :
    MeasurableSet (sheared D f) :=
  ((band_measurable hD hf 0).preimage measurable_fst).inter
    ((hD.preimage measurable_snd).inter (measurableSet_Ico.preimage
      (((hf.comp measurable_fst).const_mul 2).add (hf.comp measurable_snd))))

/-- The two determinant windows have the same joint mass after replacing
the second logarithm by twice the first plus the second. -/
theorem sheared_mass (μ : Measure X) [SFinite μ] {D : Set X} (hD : MeasurableSet D)
    {f : X → ℝ} (hf : Measurable f) {Z : ℝ≥0∞} (hZ : ∀ a, μ (band D f a) = Z) :
    μ.prod μ (sheared D f) = Z^2 := by
  rw [Measure.prod_apply (sheared_measurable hD hf)]
  have he (x : X) : μ (Prod.mk x ⁻¹' sheared D f) =
      (band D f 0).indicator (fun _ => Z) x := by
    by_cases hx : x ∈ band D f 0
    · have h : Prod.mk x ⁻¹' sheared D f = band D f (2*f x) := by
        ext y
        exact and_iff_right hx
      rw [h,hZ,indicator_of_mem hx]
    · have h : Prod.mk x ⁻¹' sheared D f = ∅ := by
        ext y
        simp only [sheared,mem_preimage,mem_ofPred_eq,hx,false_and,notMem_empty]
      rw [h,measure_empty,indicator_of_notMem hx]
  simp_rw [he]
  rw [lintegral_indicator (band_measurable hD hf 0),lintegral_const,
    Measure.restrict_apply_univ,hZ,pow_two]

end Shear


open CubicWeilUnfold (scalar scalar_nonzero scalar_finite classMass_nonzero classMass_finite)

/-- Conditional last cancellation. The two equalities are the GL₅ vector
identity and the comparison of the two selectors on GL₅ × GL₅. -/
theorem value_of_strips (P Z M : ℝ≥0∞)
    (hZ : P * Z = classMass K * scalar K ^ 24)
    (hM : Z^2 = classMass K ^ 2 / 5 * M) :
    P^2 * M / scalar K ^ 48 = 5 := by
  have h := congrArg (fun x : ℝ≥0∞ => x^2) hZ
  change (P*Z)^2 = (classMass K * scalar K ^ 24)^2 at h
  rw [mul_pow,mul_pow,hM,← pow_mul,show 24*2=48 by decide,← ENNReal.mul_div_right_comm,
    ← mul_div_assoc,mul_left_comm (P^2) (classMass K ^ 2)] at h
  have e := (ENNReal.eq_div_iff (by norm_num : (5:ℝ≥0∞) ≠ 0) (by finiteness)).mp h.symm
  rw [eq_comm,ENNReal.eq_div_iff (pow_ne_zero _ scalar_nonzero) (ENNReal.pow_ne_top scalar_finite)]
  apply (ENNReal.mul_right_inj (pow_ne_zero 2 (classMass_nonzero (K:=K)))
    (ENNReal.pow_ne_top classMass_finite)).mp
  rw [← e]
  ac_rfl


open CubicWeilUnfold (Family₃ exact₃ D₃ window localFactor correction correction_nonzero
  correction_finite discScale discScale_nonzero discScale_finite thirdMass sum_D₃_window
  cubic_mass cubicWeilCovolume_three)
open CubicWeilFinite (tuple₃)
open CubicPoint QuarticPoint CubicWeilArch

/-- Rank-three initial value of the ordinary mixed GL log-window mass.
No assumption on rank four or five enters here. -/
theorem rank_three (hW : WeilPGL2Input K) (F : Family₃ K)
    (hF : ∀ i, MeasurableSet (F i)) (he : exact₃ F) {r : ℝ} (hr : 0 < r) :
    localFactor K 3 * (∑' p : CubicAdelicClass K × Cl K,
      archGauge K 3 (D₃ F p.1 ∩ window (tuple₃ p.1 p.2) r)) = classMass K * scalar K ^ 8 := by
  have hu := cubic_mass F hF he
  rw [cubicWeilCovolume_three hW,← ENNReal.mul_div_right_comm] at hu
  have hp := (ENNReal.eq_div_iff (pow_ne_zero _ discScale_nonzero)
    (ENNReal.pow_ne_top discScale_finite)).mp hu
  unfold thirdMass at hp
  rw [mul_comm _ 3] at hp
  have hs := sum_D₃_window F hF hr
  apply (ENNReal.mul_right_inj (pow_ne_zero 8 (correction_nonzero (K:=K)))
    (ENNReal.pow_ne_top correction_finite)).mp
  rw [mul_left_comm _ (localFactor K 3)]
  change localFactor K 3 * (((2:ℝ≥0∞)^InfinitePlace.nrComplexPlaces K)^8 * _) = _
  rw [hs,mul_left_comm (localFactor K 3),mul_left_comm (localFactor K 3),← hp]
  rw [← mul_assoc (mass K / 3),
    ENNReal.div_mul_cancel (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by finiteness)]
  unfold classMass discScale
  rw [mul_pow]
  ac_rfl

end SelmerRank.PfaffianWeilSlices
