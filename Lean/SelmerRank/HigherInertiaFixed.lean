import SelmerRank.HigherInertiaFraction
import SelmerRank.FieldRestrictionH1
import SelmerRank.QuarticLocalFieldHaar
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-! A global inertia element fixes the fixed field of the closed
restriction image, by approximation at every depth in the completion. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "E" => AlgebraicClosure (LocalField v)
theorem inertia_ground_small (r : ℝ) (hr : 0 < r) :
    ∃ b : K, 0 < ‖algebraMap K F b‖ ∧ ‖algebraMap K F b‖ < r := by
  obtain ⟨a,ha,ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have hl : ‖algebraMap K F (a:K)‖ < 1 := (FinitePlace.norm_lt_one_iff_mem K v a).mpr ha
  have hn : 0 < ‖algebraMap K F (a:K)‖ := norm_pos_iff.mpr
    (_root_.map_ne_zero _ |>.mpr (fun h0 => ha0 (Subtype.ext h0)))
  obtain ⟨n,hn'⟩ := exists_pow_lt_of_lt_one hr hl
  refine ⟨(a:K)^n,?_⟩
  rw [map_pow,norm_pow]
  exact ⟨pow_pos hn n,hn'⟩

@[instance_reducible]
def inertiaNormedField (v : FinitePrime K) : NormedField (AlgebraicClosure (LocalField v)) :=
  spectralNorm.normedField (LocalField v) (AlgebraicClosure (LocalField v))

attribute [local instance] inertiaNormedField

@[instance_reducible]
def inertiaNormedAlgebra (v : FinitePrime K) : NormedAlgebra (LocalField v) (AlgebraicClosure (LocalField v)) :=
  spectralNorm.normedAlgebra (LocalField v) (AlgebraicClosure (LocalField v))

theorem inertiaUltra (v : FinitePrime K) : IsUltrametricDist (AlgebraicClosure (LocalField v)) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K:=LocalField v) (L:=AlgebraicClosure (LocalField v)))

attribute [local instance] inertiaNormedAlgebra inertiaUltra

variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure (LocalField v))
theorem inertia_ground_norm (a : K) :
    ‖i (algebraMap K (AlgebraicClosure K) a)‖ = ‖algebraMap K F a‖ := by
  rw [i.commutes,IsScalarTower.algebraMap_apply K F E,norm_algebraMap,norm_one,mul_one]

theorem inertia_fixed_approximation (τ : GaloisAut K)
    (hτ : τ ∈ (inertiaPrime i).inertia (GaloisAut K)) (x : AlgebraicClosure K)
    (y : F) (hy : algebraMap F E y = i x) : τ x = x := by
  by_contra hx
  have hd : 0 < ‖i (τ x - x)‖ := norm_pos_iff.mpr ((_root_.map_ne_zero i).mpr (sub_ne_zero.mpr hx))
  obtain ⟨b,hb,hb'⟩ := inertia_ground_small v _ hd
  obtain ⟨a,ha⟩ := Metric.denseRange_iff.mp (v.denseRange_algebraMap K) y _ hb
  rw [dist_eq_norm] at ha
  let c := algebraMap K (AlgebraicClosure K)
  have hc : ‖i (x - c a)‖ < ‖i (c b)‖ := by
    rw [map_sub,←hy,inertia_ground_norm v i]
    change ‖algebraMap F E y - i (algebraMap K (AlgebraicClosure K) a)‖ < _
    rw [i.commutes,IsScalarTower.algebraMap_apply K F E,←map_sub,norm_algebraMap,norm_one,mul_one]
    exact ha
  have hb0 : ‖i (c b)‖ ≠ 0 := by rw [inertia_ground_norm v i]; exact hb.ne'
  have hs := inertia_global_small i v (inertia_ground_norm v i) τ hτ ((x - c a) / c b)
    (by rw [map_div₀,norm_div]; exact (div_le_one (lt_of_le_of_ne (norm_nonneg _) hb0.symm)).mpr hc.le)
  rw [map_div₀ τ,map_sub τ,τ.commutes,τ.commutes,←sub_div,sub_sub_sub_cancel_right,
    map_div₀,norm_div,inertia_ground_norm v i] at hs
  exact (not_lt_of_ge hb'.le) ((div_lt_one hb).mp hs)

theorem inertia_fixed_image (τ : GaloisAut K) (hτ : τ ∈ (inertiaPrime i).inertia (GaloisAut K)) :
    τ ∈ (restriction i).range := by
  let H : ClosedSubgroup (GaloisAut K) := ⟨(restriction i).range,
    (isCompact_range (restriction_continuous i)).isClosed⟩
  change τ ∈ H.toSubgroup
  rw [← InfiniteGalois.fixingSubgroup_fixedField H,IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hfixed : i x ∈ Set.range (algebraMap F E) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    rw [← restriction_commutes]
    exact congrArg i ((IntermediateField.mem_fixedField_iff _ _).mp hx _ ⟨σ,rfl⟩)
  obtain ⟨y,hy⟩ := hfixed
  exact inertia_fixed_approximation v i τ hτ x y hy

end SelmerRank.HigherRecord

