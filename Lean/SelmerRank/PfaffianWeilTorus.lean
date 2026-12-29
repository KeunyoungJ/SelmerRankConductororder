import SelmerRank.PfaffianWeilAdeles
import SelmerRank.CubicWeilThree

/-! Finite ideal and archimedean norm of an actual idèle. The ideal
uses the valuation logarithm, so the finite factor of the module is
its positive absolute norm, with no inversion. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option Elab.async false
noncomputable section
open NumberField Filter Set MeasureTheory
open scoped Classical NumberField Topology nonZeroDivisors

namespace SelmerRank.PfaffianWeilTorus
open PfaffianWeilAdeles CubicWeilFinite
open CubicWeilUnit (Regular logNorm localLog)
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

variable {K : Type} [Field K] [NumberField K]

def order (t : TorusF K) (v : FinitePrime K) : ℤ :=
  (localValuation v (t v).val).log

theorem order_eventually (t : TorusF K) : ∀ᶠ v in cofinite, order t v = 0 := by
  filter_upwards [t.2] with v hv
  rw [order,show localValuation v (t v).val = 1 from hv,WithZero.log_one]

def ideal (t : TorusF K) : IdealUnit K :=
  Units.mk0 (∏ᶠ v : FinitePrime K, (v.asIdeal : NFFractionalIdeal K) ^ order t v)
    (finprod_ne_zero fun v => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot))

theorem ideal_count (t : TorusF K) (v : FinitePrime K) :
    FractionalIdeal.count K v (ideal t).val = order t v :=
  FractionalIdeal.count_finprod K v _ (order_eventually t)

theorem ideal_value (t : TorusF K) (v : FinitePrime K) :
    localValuation v (t v).val = WithZero.exp (FractionalIdeal.count K v (ideal t).val) := by
  rw [ideal_count,order,WithZero.exp_log ((localValuation v).ne_zero_iff.mpr (t v).ne_zero)]

theorem ideal_eq (t : TorusF K) (I : IdealUnit K)
    (h : ∀ v, localValuation v (t v).val = WithZero.exp (FractionalIdeal.count K v I.val)) :
    ideal t = I := by
  apply Units.ext
  apply fractionalIdeal_eq_of_counts (ideal t).ne_zero I.ne_zero
  intro v
  rw [ideal_count,order,h,WithZero.log_exp]

theorem ideal_mul (t u : TorusF K) : ideal (t*u) = ideal t * ideal u := by
  apply ideal_eq
  intro v
  change localValuation v ((t v).val * (u v).val) = _
  rw [map_mul,ideal_value,ideal_value,Units.val_mul,
    FractionalIdeal.count_mul K v (ideal t).ne_zero (ideal u).ne_zero,WithZero.exp_add]

theorem ideal_δ (a : Kˣ) : ideal (δTorus K a).2 = (principal a)⁻¹ := by
  apply ideal_eq
  intro v
  change localValuation v (algebraMap K (LocalField v) (a:K)) = _
  rw [localValuation_algebraMap_exp v a.ne_zero,coeffOrder_unit,ordPrime_eq_count,
    Units.val_inv_eq_inv_val,FractionalIdeal.count_inv,principal_val]

theorem ideal_one (t : TorusF K) : ideal t = 1 ↔ t ∈ torusU K := by
  constructor
  · intro h v
    change localValuation v (t v).val = 1
    rw [ideal_value,h,Units.val_one,FractionalIdeal.count_one,WithZero.exp_zero]
  · intro h
    apply ideal_eq
    intro v
    rw [Units.val_one,FractionalIdeal.count_one,WithZero.exp_zero]
    exact h v

theorem ideal_locallyConstant : IsLocallyConstant (ideal (K:=K)) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro I
  refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
  have he : ideal t = I := ht
  have hu : (fun u : TorusF K => t⁻¹ * u) ⁻¹' (torusU K : Set (TorusF K)) ∈ 𝓝 t :=
    ((torusU_open K).preimage (continuous_const.mul continuous_id)).mem_nhds
      (show t⁻¹ * t ∈ torusU K by rw [inv_mul_cancel]; exact (torusU K).one_mem)
  refine Filter.mem_of_superset hu fun u h => ?_
  have hi := (ideal_one (t⁻¹*u)).mpr h
  change ideal u = I
  calc
    _ = ideal (t*(t⁻¹*u)) := by rw [mul_inv_cancel_left]
    _ = I := by rw [ideal_mul,hi,mul_one,he]

def logTorus (t : Torus K) : ℝ :=
  logNorm (fun v => (t.1 v).val) + Real.log (norm (ideal t.2))

theorem logTorus_eq (t : Torus K) (I : IdealUnit K)
    (h : ∀ v, localValuation v (t.2 v).val = WithZero.exp (FractionalIdeal.count K v I.val)) :
    logTorus t = logNorm (fun v => (t.1 v).val) + Real.log (norm I) := by
  rw [logTorus,ideal_eq t.2 I h]

theorem logTorus_mul (t u : Torus K) : logTorus (t*u) = logTorus t + logTorus u := by
  have hr (x : Torus K) : Regular (fun v => (x.1 v).val) := fun v => (x.1 v).ne_zero
  have hn (I J : IdealUnit K) : norm (I*J) = norm I * norm J := by
    rw [CubicWeilFinite.norm,Units.val_mul,map_mul,Rat.cast_mul]
    rfl
  change logNorm ((fun v => (t.1 v).val : CubicWeilUnit.Space K) * (fun v => (u.1 v).val)) +
    Real.log (norm (ideal (t.2*u.2))) = _ + _
  rw [CubicWeilUnit.logNorm_mul (hr t) (hr u),ideal_mul,hn,
    Real.log_mul (CubicWeilFinite.norm_pos _).ne' (CubicWeilFinite.norm_pos _).ne',logTorus,logTorus]
  ring

theorem logTorus_δ (a : Kˣ) : logTorus (δTorus K a) = 0 := by
  have ha : logNorm (fun v => ((δTorus K a).1 v).val) = Real.log |(Algebra.norm ℚ (a:K) : ℝ)| := by
    rw [← Rat.cast_abs,← InfiniteAdeleRing.coe_norm_eq_abs_norm,InfiniteAdeleRing.norm_def]
    change _ = Real.log (∏ v : InfinitePlace K, ‖algebraMap K v.Completion (a:K)‖ ^ v.mult)
    rw [Real.log_prod (fun (v : InfinitePlace K) _ => pow_ne_zero _ (norm_ne_zero_iff.mpr
        (show algebraMap K v.Completion (a:K) ≠ 0 from (map_ne_zero_iff _ (algebraMap K v.Completion).injective).mpr a.ne_zero)))]
    simp only [Real.log_pow,logNorm,localLog]
    rfl
  rw [logTorus,ideal_δ,ha,CubicWeilFinite.norm,Units.val_inv_eq_inv_val,map_inv₀,principal_val,
    FractionalIdeal.absNorm_span_singleton,Rat.cast_inv,Rat.cast_abs,Real.log_inv,add_neg_cancel]

instance torusFMeasurable : MeasurableSpace (TorusF K) := borel _
instance torusFBorel : BorelSpace (TorusF K) := ⟨rfl⟩

theorem logTorus_measurable : Measurable (logTorus (K:=K)) := by
  have hm : Measurable (fun t : Torus K => (fun v => (t.1 v).val : CubicWeilUnit.Space K)) :=
    Measurable.of_eval fun v => (show Measurable (Units.val : v.Completionˣ → v.Completion) from MeasurableSpace.le_map_comap).comp ((measurable_pi_apply v).comp measurable_fst)
  have hc : Continuous (fun t : TorusF K => Real.log (norm (ideal t))) :=
    (ideal_locallyConstant.comp (fun x => Real.log (norm x))).continuous
  exact (CubicWeilUnit.logNorm_measurable.comp hm).add (hc.measurable.comp measurable_snd)

end SelmerRank.PfaffianWeilTorus
