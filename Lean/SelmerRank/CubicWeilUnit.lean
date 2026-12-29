import SelmerRank.CubicWeilCenter
import SelmerRank.UnitRegion
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
The central archimedean quotient by integral units. The projected
Dirichlet coordinates leave one infinite place free. At that place a
measurable order on the angular coordinate separates the torsion orbits,
and positive real dilation shifts the total logarithm.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option Elab.async false
noncomputable section
open MeasureTheory Set Filter NumberField NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem
open scoped Classical ENNReal Topology NumberField

namespace SelmerRank.CubicWeilUnit
open CubicWeilArch QuarticArchChart
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K]

abbrev Space (K : Type) [Field K] := ∀ v : InfinitePlace K, v.Completion

def Regular (z : Space K) := ∀ v, z v ≠ 0

def unit (u : (𝓞 K)ˣ) : Space K := fun v => algebraMap K v.Completion (u:K)

def localLog (z : Space K) (v : InfinitePlace K) := (v.mult:ℝ) * Real.log ‖z v‖

def logNorm (z : Space K) := ∑ v : InfinitePlace K,localLog z v

def coords (z : Space K) : logSpace K := fun v => localLog z v.val

def region (K : Type) [Field K] [NumberField K] : Set (Space K) :=
  coords ⁻¹' ZSpan.fundamentalDomain (unitRegionBasis K)

omit [NumberField K] in
theorem unit_norm (u : (𝓞 K)ˣ) (v : InfinitePlace K) : ‖unit u v‖ = v (u:K) := by
  exact Completion.norm_coe v ((WithAbs.equiv v.1).symm (u:K))

omit [NumberField K] in
theorem unit_regular (u : (𝓞 K)ˣ) : Regular (unit u) :=
  fun v => norm_ne_zero_iff.mp ((unit_norm u v).symm ▸ (Units.pos_at_place u v).ne')

omit [NumberField K] in
theorem regular_mul {x y : Space K} (hx : Regular x) (hy : Regular y) : Regular (x*y) :=
  fun v => mul_ne_zero (hx v) (hy v)

omit [NumberField K] in
theorem unit_mul (u w : (𝓞 K)ˣ) : unit (u*w) = unit u * unit w := by
  funext v
  simp only [unit,Pi.mul_apply,Units.val_mul,map_mul]

omit [NumberField K] in
theorem unit_one : unit (1 : (𝓞 K)ˣ) = 1 := by
  funext v
  simp only [unit,Pi.one_apply,Units.val_one,map_one]

omit [NumberField K] in
theorem localLog_mul {x y : Space K} (hx : Regular x) (hy : Regular y) (v : InfinitePlace K) :
    localLog (x*y) v = localLog x v + localLog y v := by
  rw [localLog,Pi.mul_apply,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (hx v))
    (norm_ne_zero_iff.mpr (hy v)),mul_add]
  rfl

theorem logNorm_mul {x y : Space K} (hx : Regular x) (hy : Regular y) :
    logNorm (x*y) = logNorm x + logNorm y := by
  simp only [logNorm,localLog_mul hx hy,Finset.sum_add_distrib]

theorem logNorm_unit (u : (𝓞 K)ˣ) : logNorm (unit u) = 0 := by
  simp only [logNorm,localLog,unit_norm,Units.sum_mult_mul_log]

theorem coords_unit (u : (𝓞 K)ˣ) {x : Space K} (hx : Regular x) :
    coords (unit u*x) = Units.logEmbedding K (Additive.ofMul u) + coords x := by
  ext v
  rw [coords,localLog_mul (unit_regular u) hx]
  simp only [localLog,unit_norm,Pi.add_apply,logEmbedding_component,coords]

theorem exists_region {x : Space K} (hx : Regular x) : ∃ u : (𝓞 K)ˣ, unit u*x ∈ region K := by
  obtain ⟨v,hv,_⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain (unitRegionBasis K) (coords x)
  have hv' : (v : logSpace K) ∈ Units.unitLattice K := by
    rw [← unitRegionBasis_span]
    exact v.property
  obtain ⟨u,hu⟩ := hv'
  refine ⟨u.toMul,?_⟩
  rw [region,mem_preimage,coords_unit _ hx,show Units.logEmbedding K (Additive.ofMul u.toMul) =
    (v:logSpace K) from hu.2]
  exact hv

theorem region_unit_iff {x : Space K} (hx : Regular x) (hr : x ∈ region K) (u : (𝓞 K)ˣ) :
    unit u*x ∈ region K ↔ u ∈ Units.torsion K := by
  rw [region,mem_preimage,coords_unit _ hx,← logEmbedding_eq_zero_iff]
  constructor
  · intro hu
    let v : Submodule.span ℤ (range (unitRegionBasis K)) :=
      ⟨Units.logEmbedding K (Additive.ofMul u),by
        rw [unitRegionBasis_span]
        exact ⟨Additive.ofMul u,Submodule.mem_top,rfl⟩⟩
    obtain ⟨_,_,h⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain (unitRegionBasis K) (coords x)
    have hz : (0 : Submodule.span ℤ (range (unitRegionBasis K))) +ᵥ coords x ∈
        ZSpan.fundamentalDomain (unitRegionBasis K) := by
      rw [zero_vadd]
      exact hr
    exact congrArg Subtype.val ((h v hu).trans (h 0 hz).symm)
  · intro h
    rw [h,zero_add]
    exact hr

def angle {K : Type} [Field K] (v : InfinitePlace K) (z : v.Completion) :=
  (quarticArchReal v ‖z‖)⁻¹ * z

def key (x : Space K) := embeddingReal (w₀ : InfinitePlace K).Completion (angle w₀ (x w₀))

def domain (K : Type) [Field K] [NumberField K] : Set (Space K) :=
  {x | Regular x ∧ x ∈ region K ∧ ∀ u : Units.torsion K, key x ≤ key (unit u.val*x)}

theorem key_torsion_eq {x : Space K} (hx : Regular x) (u : Units.torsion K)
    (he : key x = key (unit u.val*x)) : u.val = 1 := by
  let v := (w₀ : InfinitePlace K)
  have ha : angle v (x v) = angle v (unit u.val v * x v) :=
    (measurableEmbedding_embeddingReal v.Completion).injective he
  have hn : ‖unit u.val v‖ = 1 := (unit_norm _ _).trans (((Units.mem_torsion K).mp u.property) v)
  rw [angle,angle,norm_mul,hn,one_mul] at ha
  have hr : quarticArchReal v ‖x v‖ ≠ 0 :=
    (map_ne_zero_of_mem_nonZeroDivisors _ (quarticArchReal v).injective (mem_nonZeroDivisors_iff_ne_zero.mpr
      (norm_ne_zero_iff.mpr (hx v))))
  have hh := mul_left_cancel₀ (inv_ne_zero hr) ha
  have he' := mul_right_cancel₀ (hx v) (hh.symm.trans (one_mul _).symm)
  apply Units.ext
  apply RingOfIntegers.coe_injective
  apply (algebraMap K v.Completion).injective
  simpa only [unit,Units.val_one,map_one] using he'

theorem exists_domain {x : Space K} (hx : Regular x) : ∃ u : (𝓞 K)ˣ, unit u*x ∈ domain K := by
  obtain ⟨u,hu⟩ := exists_region hx
  let y := unit u*x
  have hy := regular_mul (unit_regular u) hx
  let : Fintype (Units.torsion K) := Fintype.ofFinite _
  obtain ⟨w,_,hw⟩ := Finset.exists_min_image Finset.univ
    (fun t : Units.torsion K => key (unit t.val*y)) Finset.univ_nonempty
  refine ⟨w.val*u,?_⟩
  rw [unit_mul,mul_assoc]
  refine ⟨regular_mul (unit_regular _) hy,(region_unit_iff hy hu _).mpr w.property,?_⟩
  intro t
  rw [← mul_assoc (unit t.val) (unit w.val),← unit_mul]
  exact hw (t*w) (Finset.mem_univ _)

theorem unique_domain {x : Space K} (hx : x ∈ domain K) (u : (𝓞 K)ˣ)
    (hu : unit u*x ∈ domain K) : u = 1 := by
  let t : Units.torsion K := ⟨u,(region_unit_iff hx.1 hx.2.1 u).mp hu.2.1⟩
  apply key_torsion_eq hx.1 t
  have hi := hu.2.2 t⁻¹
  change key (unit u*x) ≤ key (unit u⁻¹*(unit u*x)) at hi
  rw [← mul_assoc,← unit_mul,inv_mul_cancel,unit_one,one_mul] at hi
  exact le_antisymm (hx.2.2 t) hi

theorem domain_exact {x : Space K} (hx : Regular x) : ∃! u : (𝓞 K)ˣ, unit u*x ∈ domain K := by
  obtain ⟨u,hu⟩ := exists_domain hx
  refine ⟨u,hu,fun v hv => ?_⟩
  have h : unit (v*u⁻¹)*(unit u*x) ∈ domain K := by
    rw [← mul_assoc,← unit_mul,inv_mul_cancel_right]
    exact hv
  exact mul_inv_eq_one.mp (unique_domain hu _ h)

theorem key_measurable : Measurable (key (K:=K)) := by
  let v := (w₀ : InfinitePlace K)
  have h : Measurable (fun z : v.Completion => angle v z) :=
    ((quarticArchReal_isometry v).continuous.measurable.comp measurable_norm).inv.mul measurable_id
  exact (measurable_embeddingReal _).comp (h.comp (measurable_pi_apply v))

theorem coords_measurable : Measurable (coords (K:=K)) := by
  apply Measurable.of_eval
  intro v
  exact ((measurable_pi_apply v.val).norm.log).const_mul _

theorem logNorm_measurable : Measurable (logNorm (K:=K)) := by
  unfold logNorm localLog
  fun_prop

theorem domain_measurable : MeasurableSet (domain K) := by
  have h : MeasurableSet {x : Space K | Regular x} := by
    simp only [Regular,ofPred_forall]
    exact MeasurableSet.iInter fun v =>
      ((measurableSet_singleton (0 : v.Completion)).compl.preimage (measurable_pi_apply v))
  have hreg : MeasurableSet (region K) :=
    (ZSpan.fundamentalDomain_measurableSet (unitRegionBasis K)).preimage coords_measurable
  change MeasurableSet ({x : Space K | Regular x} ∩ (region K ∩
    {x | ∀ u : Units.torsion K, key x ≤ key (unit u.val*x)}))
  refine h.inter (hreg.inter ?_)
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun u =>
    measurableSet_le key_measurable (key_measurable.comp (measurable_const_mul _))

def dilation (a : ℝ) : Space K := fun v =>
  if v = w₀ then quarticArchReal v (Real.exp (a/v.mult)) else 1

theorem dilation_regular (a : ℝ) : Regular (dilation (K:=K) a) := by
  intro v
  unfold dilation
  split
  · exact norm_ne_zero_iff.mp (by rw [quarticArchReal_norm,abs_of_pos (Real.exp_pos _)]; positivity)
  · exact one_ne_zero

theorem dilation_log (a : ℝ) : logNorm (dilation (K:=K) a) = a := by
  rw [logNorm,Finset.sum_eq_single w₀]
  · simp only [localLog,dilation,ite_true,quarticArchReal_norm,abs_of_pos (Real.exp_pos _),
      Real.log_exp]
    exact mul_div_cancel₀ _ mult_coe_ne_zero
  · intro v _ hv
    simp [localLog,dilation,hv]
  · simp

theorem dilation_coords (a : ℝ) (x : Space K) : coords (dilation a*x) = coords x := by
  funext v
  simp [coords,localLog,dilation,v.property]

theorem dilation_key (a : ℝ) (x : Space K) : key (dilation a*x) = key x := by
  let v := (w₀ : InfinitePlace K)
  let r := Real.exp (a/v.mult)
  have hr : 0 < r := Real.exp_pos _
  have h₁ : dilation a v = quarticArchReal v r := ite_eq_left rfl
  have h₂ : quarticArchReal v r ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [quarticArchReal_norm,abs_of_pos hr]; exact hr.ne')
  have h : angle v ((dilation a*x : Space K) v) = angle v (x v) := by
    rw [angle,angle,Pi.mul_apply,h₁,norm_mul,quarticArchReal_norm,abs_of_pos hr,
      map_mul,mul_inv_rev,mul_assoc,inv_mul_cancel_left₀ h₂]
  exact congrArg (embeddingReal _) h

theorem dilation_domain (a : ℝ) (x : Space K) : dilation a*x ∈ domain K ↔ x ∈ domain K := by
  have hr : Regular (dilation a*x) ↔ Regular x := by
    refine ⟨fun h v hv => h v (by rw [Pi.mul_apply,hv,mul_zero]),regular_mul (dilation_regular a)⟩
  have he (u : Units.torsion K) : key (unit u.val*(dilation a*x)) = key (unit u.val*x) := by
    rw [mul_left_comm,dilation_key]
  simp only [domain,mem_ofPred_eq,hr,region,mem_preimage,dilation_coords,dilation_key,he]

section
variable {F : Type} [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F]

theorem central_mul {μ : Measure F} {d : ℕ} (h : scaleLaw μ d) {z : F} (hz : z ≠ 0) :
    MeasurePreserving (fun x => z*x) (central μ d) (central μ d) := by
  have hp : MeasurePreserving (fun x => z*x) μ (scaleFactor d z • μ) :=
    ⟨(continuous_const.mul continuous_id).measurable,h z hz⟩
  have h0 : scaleFactor d z ≠ 0 := by unfold scaleFactor; positivity
  have hm := scaleFactor_measurable (F:=F) d
  refine ⟨hp.measurable,?_⟩
  ext S hS
  apply (ENNReal.mul_right_inj h0 (factor_ne_top d z)).mp
  rw [central,Measure.map_apply hp.measurable hS,withDensity_apply _ (hp.measurable hS),
    withDensity_apply _ hS,← lintegral_const_mul _ hm]
  change _ = scaleFactor d z • ∫⁻ x in S,scaleFactor d x ∂μ
  rw [← lintegral_smul_measure,
    ← Measure.restrict_smul,← hp.setLIntegral_comp_preimage hS hm]
  apply lintegral_congr
  intro x
  rw [scaleFactor,scaleFactor,scaleFactor,norm_mul,mul_inv,mul_pow,ENNReal.ofReal_mul (by positivity)]
end

local instance center_sigma (v : InfinitePlace K) :
    SigmaFinite (central (mixedPlaceVolume v) v.mult) :=
  SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)

theorem archCentral_mul {z : Space K} (hz : Regular z) :
    MeasurePreserving (fun x => z*x) (archCentral K) (archCentral K) :=
  measurePreserving_pi _ _ (f:=fun v => fun x => z v * x) (fun v => central_mul (mixed_scale v) (hz v))

def strip (K : Type) [Field K] [NumberField K] (a b : ℝ) : Set (Space K) :=
  domain K ∩ logNorm ⁻¹' Ico a b

theorem strip_measurable (a b : ℝ) : MeasurableSet (strip K a b) :=
  domain_measurable.inter (measurableSet_Ico.preimage logNorm_measurable)

theorem strip_shift (a b t : ℝ) :
    archCentral K (strip K (a+t) (b+t)) = archCentral K (strip K a b) := by
  have he : (fun x => dilation t*x) ⁻¹' strip K (a+t) (b+t) = strip K a b := by
    ext x
    simp only [strip,mem_preimage,mem_inter_iff,dilation_domain]
    refine and_congr_right fun hx => ?_
    rw [logNorm_mul (dilation_regular t) hx.1,dilation_log,mem_Ico,mem_Ico,add_comm t,
      add_le_add_iff_right,add_lt_add_iff_right]
  rw [← (archCentral_mul (dilation_regular t)).measure_preimage
    (strip_measurable (a+t) (b+t)).nullMeasurableSet,he]

def mass (K : Type) [Field K] [NumberField K] : ℝ≥0∞ := archCentral K (strip K 0 1)

theorem strip_sum (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    archCentral K (strip K 0 (a+b)) =
      archCentral K (strip K 0 a) + archCentral K (strip K 0 b) := by
  have hd : Disjoint (strip K 0 a) (strip K a (a+b)) := by
    refine Set.disjoint_left.mpr fun _ hx hy => ?_
    exact hx.2.2.not_ge hy.2.1
  have he : strip K 0 a ∪ strip K a (a+b) = strip K 0 (a+b) := by
    rw [strip,strip,strip,← inter_union_distrib_left,← preimage_union,
      Ico_union_Ico_eq_Ico ha (le_add_of_nonneg_right hb)]
  have hv := strip_shift (K:=K) 0 b a
  rw [zero_add,add_comm b a] at hv
  rw [← he,measure_union hd (strip_measurable _ _),hv]

theorem strip_multiple (m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    archCentral K (strip K 0 (m*r)) = (m:ℝ≥0∞) * archCentral K (strip K 0 r) := by
  induction m with
  | zero => simp [strip]
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,strip_sum _ _ (by positivity) hr,ih,
      Nat.cast_succ,add_mul,one_mul]

def logSlice (K : Type) [Field K] [NumberField K] (m : ℕ) (a : ℝ) : Set (Space K) :=
  domain K ∩ (fun x => a + m*logNorm x) ⁻¹' Ico 0 1

theorem logSlice_measurable (m : ℕ) (a : ℝ) : MeasurableSet (logSlice K m a) :=
  domain_measurable.inter (measurableSet_Ico.preimage
    (measurable_const.add (logNorm_measurable.const_mul _)))

theorem logSlice_mass (m : ℕ) (hm : 0 < m) (a : ℝ) :
    archCentral K (logSlice K m a) = mass K / (m:ℝ≥0∞) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have he : logSlice K m a = strip K (0+(-a/m)) (1/m+(-a/m)) := by
    ext x
    simp only [logSlice,strip,mem_inter_iff,mem_preimage,mem_Ico,zero_add,← add_div]
    rw [div_le_iff₀ hp,lt_div_iff₀ hp]
    refine and_congr_right fun _ => ?_
    constructor <;> intro h <;> constructor <;> linarith
  have hh := strip_multiple (K:=K) m (1/m) (by positivity)
  rw [mul_one_div_cancel hp.ne'] at hh
  rw [he,strip_shift,mass,hh,mul_comm,ENNReal.mul_div_cancel_right (by positivity) (by finiteness)]

theorem archCentral_ne_zero : archCentral K ≠ 0 := by
  rw [Ne,← Measure.measure_univ_eq_zero,archCentral,Measure.pi_univ]
  apply Finset.prod_ne_zero_iff.mpr
  intro v _
  rw [central,Ne,withDensity_apply_eq_zero (scaleFactor_measurable _),inter_univ]
  intro h
  have h₁ : ∀ᵐ z ∂mixedPlaceVolume v, scaleFactor v.mult z = 0 := by
    rw [ae_iff]
    exact h
  have h₂ : ∀ᵐ z ∂mixedPlaceVolume v, z ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton _)
  obtain ⟨z,hz,hz'⟩ := (h₁.and h₂).exists
  exact (show 0 < scaleFactor v.mult z by unfold scaleFactor; positivity).ne' hz

theorem mass_pos : 0 < mass K := by
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  let : Countable (𝓞 K) := (RingOfIntegers.coe_injective (K:=K)).countable
  let : Countable (𝓞 K)ˣ := (show Function.Injective (Units.val : (𝓞 K)ˣ → 𝓞 K) from
    fun _ _ h => Units.ext h).countable
  let : NeZero (archCentral K) := ⟨archCentral_ne_zero⟩
  by_contra! hn
  have h₀ : mass K = 0 := nonpos_iff_eq_zero.mp hn
  have h (u : (𝓞 K)ˣ) (k : ℤ) :
      ∀ᵐ x ∂archCentral K, unit u*x ∉ strip K k (1+k) := by
    have hv := strip_shift (K:=K) 0 1 k
    rw [zero_add] at hv
    have hr : ∀ᵐ x ∂archCentral K, x ∉ strip K k (1+k) :=
      compl_mem_ae_iff.mpr (hv.trans h₀)
    exact (archCentral_mul (unit_regular u)).quasiMeasurePreserving.ae hr
  have ha : ∀ᵐ x ∂archCentral K, ∀ u : (𝓞 K)ˣ, ∀ k : ℤ, unit u*x ∉ strip K k (1+k) :=
    ae_all_iff.mpr fun u => ae_all_iff.mpr (h u)
  obtain ⟨x,hx,hnx⟩ := (central_nonzero.and ha).exists
  obtain ⟨u,hu⟩ := exists_domain hx
  let r := logNorm (unit u*x)
  exact hnx u ⌊r⌋ ⟨hu,Int.floor_le r,by rw [add_comm]; exact Int.lt_floor_add_one r⟩

theorem strip_log_bound : ∃ R : ℝ, 0 ≤ R ∧
    ∀ x ∈ strip K 0 1, ∀ v : InfinitePlace K, |Real.log ‖x v‖| ≤ R := by
  let B : ℝ := ∑ i, ‖unitRegionBasis K i‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => norm_nonneg _
  let R := (Fintype.card (InfinitePlace K):ℝ)*B
  have hR : 0 ≤ R := by positivity
  refine ⟨1+R,by positivity,?_⟩
  intro x hx v
  have hf := (ZSpan.fract_eq_self (b:=unitRegionBasis K) (x:=coords x)).mpr hx.1.2.1
  have hn : ‖coords x‖ ≤ B := by
    rw [← hf]
    exact ZSpan.norm_fract_le _ _
  have hh (w : InfinitePlace K) (hw : w ≠ w₀) : |localLog x w| ≤ B :=
    (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm (coords x) ⟨w,hw⟩).trans hn)
  have hb : |localLog x v| ≤ 1+R := by
    by_cases hv : v = w₀
    · subst v
      have he : localLog x w₀ = logNorm x - ∑ w ∈ Finset.univ.erase w₀, localLog x w := by
        rw [logNorm,← Finset.sum_erase_add _ _ (Finset.mem_univ w₀)]
        ring
      rw [he]
      apply (abs_sub _ _).trans
      refine add_le_add (by rw [abs_of_nonneg hx.2.1]; exact hx.2.2.le) ?_
      calc
        _ ≤ ∑ w ∈ Finset.univ.erase w₀, |localLog x w| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w ∈ Finset.univ.erase (w₀ : InfinitePlace K), B := Finset.sum_le_sum fun w hw =>
          hh w (Finset.ne_of_mem_erase hw)
        _ ≤ R := by
          rw [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) hB
    · exact (hh v hv).trans ((le_mul_of_one_le_left hB
        (show 1 ≤ (Fintype.card (InfinitePlace K):ℝ) by exact_mod_cast Fintype.card_pos)).trans
        (le_add_of_nonneg_left zero_le_one))
  rw [localLog,abs_mul,Nat.abs_cast] at hb
  exact (le_mul_of_one_le_left (abs_nonneg _) one_le_mult).trans hb

def annulus (v : InfinitePlace K) (R : ℝ) : Set v.Completion :=
  {z | Real.exp (-R) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp R}

omit [NumberField K] in
theorem annulus_finite (v : InfinitePlace K) (R : ℝ) :
    central (mixedPlaceVolume v) v.mult (annulus v R) ≠ ⊤ := by
  have hm : MeasurableSet (annulus v R) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hf : mixedPlaceVolume v (annulus v R) ≠ ⊤ := by
    refine ne_of_lt ((measure_mono ?_).trans_lt
      ((isCompact_closedBall (0 : v.Completion) (Real.exp R)).measure_lt_top))
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hz.2
  let c := ENNReal.ofReal (Real.exp R ^ v.mult)
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [central,withDensity_apply _ hm]
  apply ne_of_lt
  calc
    _ ≤ ∫⁻ _z in annulus v R, c ∂mixedPlaceVolume v := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hm] with z hz
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ _)
      have he := inv_anti₀ (Real.exp_pos (-R)) hz.1
      simpa [Real.exp_neg] using he
    _ < ⊤ := by
      rw [lintegral_const,Measure.restrict_apply_univ]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hc hf)

theorem mass_ne_top : mass K ≠ ⊤ := by
  obtain ⟨R,_,hR⟩ := strip_log_bound (K:=K)
  have hs : strip K 0 1 ⊆ Set.pi univ (fun v => annulus v R) := by
    intro x hx v _
    have hp : 0 < ‖x v‖ := norm_pos_iff.mpr (hx.1.1 v)
    obtain ⟨ha,hb⟩ := abs_le.mp (hR x hx v)
    have h₁ := Real.exp_le_exp.mpr ha
    have h₂ := Real.exp_le_exp.mpr hb
    rw [Real.exp_log hp] at h₁ h₂
    exact ⟨h₁,h₂⟩
  refine ne_of_lt ((measure_mono hs).trans_lt ?_)
  rw [archCentral,Measure.pi_pi]
  exact lt_top_iff_ne_top.mpr (ENNReal.prod_ne_top (fun v _ => annulus_finite v R))

theorem archCentral_sigma (K : Type) [Field K] [NumberField K] : SigmaFinite (archCentral K) := by
  unfold archCentral
  infer_instance

section
variable {X : Type} [MeasurableSpace X]

/-- The translation may vary measurably with the projective point,
the selected finite ideal and any remaining base coordinates. -/
def slice (K : Type) [Field K] [NumberField K] (m : ℕ) (a : X → ℝ) : Set (Space K × X) :=
  {w | w.1 ∈ logSlice K m (a w.2)}

theorem slice_measurable (m : ℕ) {a : X → ℝ} (ha : Measurable a) :
    MeasurableSet (slice K m a) :=
  (domain_measurable.preimage measurable_fst).inter
    (measurableSet_Ico.preimage ((ha.comp measurable_snd).add
      ((logNorm_measurable.comp measurable_fst).const_mul _)))

theorem project_slice (μ : Measure X) [SFinite μ] (m : ℕ) (hm : 0 < m)
    {a : X → ℝ} (ha : Measurable a) :
    MeasurePreserving Prod.snd (((archCentral K).prod μ).restrict (slice K m a))
      ((mass K / (m:ℝ≥0∞)) • μ) := by
  let : SigmaFinite (archCentral K) := archCentral_sigma K
  refine ⟨measurable_snd,?_⟩
  ext S hS
  rw [Measure.map_apply measurable_snd hS,Measure.restrict_apply (measurable_snd hS),
    Measure.prod_apply_symm ((measurable_snd hS).inter (slice_measurable m ha)),
    Measure.smul_apply,smul_eq_mul]
  have he (x : X) :
      archCentral K ((fun z => (z,x)) ⁻¹' (Prod.snd ⁻¹' S ∩ slice K m a)) =
        S.indicator (fun _ => mass K / (m:ℝ≥0∞)) x := by
    by_cases hx : x ∈ S
    · have h : (fun z => (z,x)) ⁻¹' (Prod.snd ⁻¹' S ∩ slice K m a) = logSlice K m (a x) := by
        ext z
        exact and_iff_right hx
      rw [h,logSlice_mass m hm,indicator_of_mem hx]
    · have h : (fun z => (z,x)) ⁻¹' (Prod.snd ⁻¹' S ∩ slice K m a) = ∅ := by
        ext z
        simp [hx]
      rw [h,measure_empty,indicator_of_notMem hx]
  simp_rw [he]
  rw [lintegral_indicator hS,lintegral_const,Measure.restrict_apply_univ]

theorem lift_slice {G : Type} [MeasurableSpace G] {ν : Measure G}
    {μ : Measure X} [SFinite μ] {f : G → Space K × X}
    (hf : MeasurePreserving f ν ((archCentral K).prod μ))
    (m : ℕ) (hm : 0 < m) {a : X → ℝ} (ha : Measurable a) :
    MeasurePreserving (Prod.snd ∘ f) (ν.restrict (f ⁻¹' slice K m a))
      ((mass K / (m:ℝ≥0∞)) • μ) := by
  apply (project_slice μ m hm ha).comp
  refine ⟨hf.measurable,?_⟩
  rw [← Measure.restrict_map hf.measurable (slice_measurable m ha),hf.map_eq]
end

open QuarticPoint CubicPoint

theorem projectiveTwo_slice {a : QuarticArchGroup K → ℝ} (ha : Measurable a) :
    MeasurePreserving (Prod.snd ∘ projectiveTwo)
      ((((2:ℝ≥0∞)^nrComplexPlaces K)^3 • archGauge K 2).restrict
        (projectiveTwo ⁻¹' slice K 2 a))
      ((mass K / 2) • quarticWeilArchGauge K) := by
  let : SFinite (quarticWeilArchGauge K) := by
    rw [quarticWeilArchGauge_eq]
    infer_instance
  simpa only [Nat.cast_ofNat] using lift_slice projectiveTwo_weil 2 (by decide) ha

theorem projectiveThree_slice {a : CubicArchGroup K → ℝ} (ha : Measurable a) :
    MeasurePreserving (Prod.snd ∘ projectiveThree)
      ((((2:ℝ≥0∞)^nrComplexPlaces K)^8 • archGauge K 3).restrict
        (projectiveThree ⁻¹' slice K 3 a))
      ((mass K / 3) • CubicArchHaar.weilGauge K) := by
  simpa only [Nat.cast_ofNat] using lift_slice projectiveThree_weil 3 (by decide) ha

end SelmerRank.CubicWeilUnit
