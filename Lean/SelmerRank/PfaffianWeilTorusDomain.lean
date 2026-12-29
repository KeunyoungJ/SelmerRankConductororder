import SelmerRank.PfaffianWeilTorus
import SelmerRank.HigherWeilPair

/-! A right selector for the idèles, with independent integral unit
and ideal class normalizations. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option Elab.async false
noncomputable section
open NumberField Filter Set MeasureTheory
open scoped Classical NumberField Topology ENNReal nonZeroDivisors

namespace SelmerRank.PfaffianWeilTorus
open PfaffianWeilAdeles CubicWeilFinite CubicNormIndex
open CubicWeilUnit (Regular logNorm localLog)
open CubicWeilArch (archCentral)
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

variable {K : Type} [Field K] [NumberField K]

abbrev Arch (K : Type) [Field K] := ∀ v : InfinitePlace K, v.Completionˣ
def val (z : Arch K) : CubicWeilUnit.Space K := fun v => (z v).val

omit [NumberField K] in
theorem val_measurable : Measurable (val (K:=K)) :=
  Measurable.of_eval fun v => (show Measurable (Units.val : v.Completionˣ → v.Completion)
    from MeasurableSpace.le_map_comap).comp (measurable_pi_apply v)

omit [NumberField K] in
theorem val_regular (z : Arch K) : Regular (val z) := fun v => (z v).ne_zero

theorem val_integralUnits (z : Torus K) (u : (𝓞 K)ˣ) :
    val (z * δTorus K (integralUnits K u)).1 = CubicWeilUnit.unit u * val z.1 := by
  rw [mul_comm]
  rfl

theorem ideal_factor (I : IdealUnit K) :
    ∃ a : Kˣ, I = principal a * rep (ClassGroup.mk K I) := by
  obtain ⟨a,ha⟩ := fractionalIdeal_chosenContent I.val I.ne_zero
  refine ⟨a,Units.ext ?_⟩
  rw [Units.val_mul,principal_val,rep,FractionalIdeal.coe_mk0]
  have he : Units.mk0 I.val I.ne_zero = I := Units.ext rfl
  rw [he] at ha
  exact ha

theorem ideal_countable : Countable (IdealUnit K) := by
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  let : Countable Kˣ := (show Function.Injective (Units.val : Kˣ → K) from fun _ _ h => Units.ext h).countable
  apply Function.Surjective.countable (f:=fun p : Kˣ × Cl K => principal p.1 * rep p.2)
  intro I
  obtain ⟨a,ha⟩ := ideal_factor I
  exact ⟨(a,ClassGroup.mk K I),ha.symm⟩

def domain (K : Type) [Field K] [NumberField K] : Set (Torus K) :=
  {z | val z.1 ∈ CubicWeilUnit.domain K ∧ ∃ c : Cl K, ideal z.2 = rep c}

theorem domain_measurable : MeasurableSet (domain K) := by
  have he : domain K = (val ∘ Prod.fst) ⁻¹' CubicWeilUnit.domain K ∩
      ⋃ c : Cl K, Prod.snd ⁻¹' (ideal ⁻¹' {rep c}) := by
    ext z
    simp [domain]
  rw [he]
  refine (CubicWeilUnit.domain_measurable.preimage (val_measurable.comp measurable_fst)).inter
    (MeasurableSet.iUnion fun c => ?_)
  exact ((IsLocallyConstant.iff_isOpen_fiber.mp ideal_locallyConstant (rep c)).measurableSet).preimage
    measurable_snd

theorem exists_domain (z : Torus K) : ∃ a : Kˣ, z * δTorus K a ∈ domain K := by
  obtain ⟨a,ha⟩ := ideal_factor (ideal z.2)
  have he : ideal (z * δTorus K a).2 = rep (ClassGroup.mk K (ideal z.2)) := by
    rw [Prod.snd_mul,ideal_mul,ideal_δ,mul_comm,inv_mul_eq_iff_eq_mul]
    exact ha
  obtain ⟨u,hu⟩ := CubicWeilUnit.exists_domain (val_regular (z * δTorus K a).1)
  refine ⟨a*integralUnits K u,?_⟩
  rw [map_mul,← mul_assoc]
  refine ⟨by rw [val_integralUnits]; exact hu,ClassGroup.mk K (ideal z.2),?_⟩
  have hp : principal (integralUnits K u) = 1 := (principal_one_iff _).mpr ⟨u,rfl⟩
  rw [Prod.snd_mul,ideal_mul,ideal_δ,hp,inv_one,mul_one,he]

theorem unique_domain {z : Torus K} (hz : z ∈ domain K) (a : Kˣ)
    (ha : z * δTorus K a ∈ domain K) : a = 1 := by
  obtain ⟨hz,c,hc⟩ := hz
  obtain ⟨ha,d,hd⟩ := ha
  rw [Prod.snd_mul,ideal_mul,ideal_δ,hc] at hd
  have he := congrArg (ClassGroup.mk K) hd
  rw [map_mul,map_inv,principal_class,rep_class,rep_class,inv_one,mul_one] at he
  subst d
  have hp : principal a = 1 := by
    have h : (principal a)⁻¹ = 1 := mul_left_cancel (hd.trans (mul_one _).symm)
    exact inv_eq_one.mp h
  obtain ⟨u,rfl⟩ := (principal_one_iff a).mp hp
  rw [val_integralUnits] at ha
  rw [CubicWeilUnit.unique_domain hz u ha,map_one]

theorem domain_exact (K : Type) [Field K] [NumberField K] :
    WeilExtension.RightDomain (δTorus K) (domain K) := by
  intro z
  obtain ⟨a,ha⟩ := exists_domain z
  refine ⟨a,ha,fun b hb => ?_⟩
  exact (inv_mul_eq_one.mp (unique_domain ha (a⁻¹*b)
    (by rw [map_mul,map_inv,mul_assoc,mul_inv_cancel_left]; exact hb))).symm

def finiteCompact (K : Type) [Field K] [NumberField K] :
    TopologicalSpace.PositiveCompacts (TorusF K) :=
  ⟨⟨(torusU K : Set (TorusF K)),torusU_compact K⟩,
    by rw [(torusU_open K).interior_eq]; exact ⟨1,(torusU K).one_mem⟩⟩

def finiteHaar (K : Type) [Field K] [NumberField K] : Measure (TorusF K) :=
  Measure.haarMeasure (finiteCompact K)

instance finiteHaar_isHaar : (finiteHaar K).IsHaarMeasure := by
  unfold finiteHaar
  infer_instance

theorem finiteHaar_self : finiteHaar K (torusU K : Set (TorusF K)) = 1 :=
  Measure.haarMeasure_self (K₀:=finiteCompact K)

theorem ideal_surjective : Function.Surjective (ideal (K:=K)) := by
  intro I
  let t := canonical (fun _ : Fin 1 => I⁻¹)
  have ht : Frame (fun _ : Fin 1 => I⁻¹) t := canonical_frame _
  have hh : ∀ᶠ v in cofinite, t v 0 ∈ PfaffianWeilLocal.unit v := by
    filter_upwards [ht.finite] with v hv
    rw [hv]
    exact (PfaffianWeilLocal.unit v).one_mem
  refine ⟨RestrictedProduct.mk (fun v => t v 0) hh,ideal_eq _ _ (fun v => ?_)⟩
  change localValuation v (t v 0).val = _
  rw [ht.value,Units.val_inv_eq_inv_val,FractionalIdeal.count_inv,neg_neg]

theorem fiber_open (I : IdealUnit K) : IsOpen (ideal ⁻¹' {I}) :=
  IsLocallyConstant.iff_isOpen_fiber.mp ideal_locallyConstant I

theorem finiteHaar_fiber (I : IdealUnit K) : finiteHaar K (ideal ⁻¹' {I}) = 1 := by
  obtain ⟨z,rfl⟩ := ideal_surjective I
  have he : ideal ⁻¹' {ideal z} =
      (fun t => z⁻¹*t) ⁻¹' (torusU K : Set (TorusF K)) := by
    ext t
    change ideal t = ideal z ↔ z⁻¹*t ∈ torusU K
    rw [← ideal_one]
    conv_rhs => rw [← mul_right_inj (ideal z),← ideal_mul,mul_inv_cancel_left,mul_one]
  rw [he,measure_preimage_mul,finiteHaar_self]

instance finiteHaar_sigma : SigmaFinite (finiteHaar K) := by
  let : Countable (IdealUnit K) := ideal_countable
  refine Measure.sigmaFinite_of_countable (Set.countable_range (fun I : IdealUnit K => ideal ⁻¹' {I})) ?_ ?_
  · rintro _ ⟨I,rfl⟩
    rw [finiteHaar_fiber]
    exact ENNReal.one_lt_top
  · ext t
    exact iff_of_true ⟨_,⟨ideal t,rfl⟩,rfl⟩ (mem_univ t)

def lift (x : CubicWeilUnit.Space K) : Arch K :=
  fun v => if h : x v ≠ 0 then Units.mk0 (x v) h else 1

omit [NumberField K] in
theorem val_lift {x : CubicWeilUnit.Space K} (hx : Regular x) : val (lift x) = x := by
  funext v
  simp [val,lift,hx v]

omit [NumberField K] in
theorem lift_measurable : Measurable (lift (K:=K)) := by
  apply Measurable.of_eval
  intro v
  apply measurable_comap_iff.mpr
  have he : (Units.val : v.Completionˣ → v.Completion) ∘ (fun x => lift (K:=K) x v) =
      fun x => if x v ≠ 0 then x v else 1 := by
    funext x
    by_cases h : x v = 0 <;> simp [lift,h]
  rw [he]
  exact Measurable.ite (((measurable_pi_apply v) (measurableSet_singleton 0)).compl)
    (measurable_pi_apply v) measurable_const

def archMeasure (K : Type) [Field K] [NumberField K] : Measure (Arch K) :=
  (archCentral K).map lift

instance archMeasure_sfinite : SFinite (archMeasure K) := by
  let : SigmaFinite (archCentral K) := CubicWeilUnit.archCentral_sigma K
  unfold archMeasure
  infer_instance

theorem val_preserving : MeasurePreserving (val (K:=K)) (archMeasure K) (archCentral K) := by
  refine ⟨val_measurable,?_⟩
  rw [archMeasure,Measure.map_map val_measurable lift_measurable]
  have he : (val ∘ lift) =ᵐ[archCentral K] id := by
    filter_upwards [CubicWeilArch.central_nonzero] with x hx
    exact val_lift hx
  rw [Measure.map_congr he,Measure.map_id]

def measure (K : Type) [Field K] [NumberField K] : Measure (Torus K) :=
  (archMeasure K).prod (finiteHaar K)

instance measure_sfinite : SFinite (measure K) := by
  unfold measure
  infer_instance

open HigherWeilPair (strip)
open CubicWeilUnfold (classMass)
open CubicWeilUnit (logSlice logSlice_mass logSlice_measurable)

def piece (n : ℕ) (a : ℝ) (c : Cl K) : Set (Torus K) :=
  (val ⁻¹' logSlice K n (a + n * Real.log (norm (rep c)))) ×ˢ (ideal ⁻¹' {rep c})

theorem piece_measurable (n : ℕ) (a : ℝ) (c : Cl K) : MeasurableSet (piece n a c) :=
  ((logSlice_measurable _ _).preimage val_measurable).prod (fiber_open _).measurableSet

theorem piece_mass (n : ℕ) (hn : 0 < n) (a : ℝ) (c : Cl K) :
    measure K (piece n a c) = CubicWeilUnit.mass K / (n:ℝ≥0∞) := by
  rw [measure,piece,Measure.prod_prod,finiteHaar_fiber,mul_one,
    val_preserving.measure_preimage (logSlice_measurable _ _).nullMeasurableSet,logSlice_mass n hn]

theorem strip_eq (n : ℕ) (a : ℝ) :
    strip (domain K) logTorus n a = ⋃ c : Cl K, piece n a c := by
  ext t
  have he (c : Cl K) (hc : ideal t.2 = rep c) :
      a + n * logTorus t = a + n * Real.log (norm (rep c)) + n * logNorm (val t.1) := by
    rw [logTorus,hc]
    change a + n * (logNorm (val t.1) + _) = _
    ring
  simp only [strip,domain,mem_inter_iff,mem_ofPred_eq,mem_preimage,mem_iUnion,
    piece,mem_prod,logSlice,mem_singleton_iff]
  constructor
  · rintro ⟨⟨h,⟨c,hc⟩⟩,ht⟩
    exact ⟨c,⟨h,(he c hc) ▸ ht⟩,hc⟩
  · rintro ⟨c,⟨h,ht⟩,hc⟩
    exact ⟨⟨h,c,hc⟩,by rw [he c hc]; exact ht⟩

/-- The true idelic scalar, including every finite ideal class, has
the same mass on every translated log strip. -/
theorem strip_mass (n : ℕ) (hn : 0 < n) (a : ℝ) :
    measure K (strip (domain K) logTorus n a) = classMass K / (n:ℝ≥0∞) := by
  let : Fintype (Cl K) := Fintype.ofFinite _
  have hd : Pairwise (Function.onFun Disjoint (piece (K:=K) n a)) := by
    intro c d hcd
    refine Set.disjoint_left.mpr (fun t ht ht' => hcd ?_)
    have h : rep c = rep d := (show ideal t.2 = rep c from ht.2).symm.trans ht'.2
    rw [← rep_class c,h,rep_class]
  rw [strip_eq,measure_iUnion hd (piece_measurable n a)]
  simp_rw [piece_mass n hn a]
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,classMass,
    Nat.card_eq_fintype_card,mul_div_assoc]

end SelmerRank.PfaffianWeilTorus
