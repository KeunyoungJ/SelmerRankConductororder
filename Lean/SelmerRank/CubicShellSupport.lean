import SelmerRank.CubicShellDefinable
import SelmerRank.QuarticShellWindowSupport

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open Matrix NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open scoped Classical NumberField MatrixGroups BigOperators Matrix.Norms.Elementwise

namespace SelmerRank.CubicPoint
open CubicSiegel QuarticPoint
variable {K : Type} [Field K] [NumberField K] {P D : Type}

theorem cubicShellWindow_measurable [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {Ω : (P × ArchPair K) × D → Prop} (hΩ : RealExpRegion _ Ω) (d : ℝ)
    (a : IntegralContent K) (Z : ℝ) (g : CubicArchGroup K) (t : P) :
    MeasurableSet (cubicShellWindow Ω d a Z g t) := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : BorelSpace (Fin 10 → mixedSpace K) := Pi.borelSpace
  rw [cubicShellWindow_eq]
  have h := (cubicShellWindowGraph_definable hΩ d).sigmaCompact_projection
  exact RealExpRegion.sigmaMeasurable (RealExpRegion.sigmaPreimage
    (f:=fun y : Fin 10 → mixedSpace K => (cubicShellParams a Z g t,y)) (by fun_prop) h)

theorem cubicShellScale_pos (Z : ℝ) (hZ : 0 < Z) : 0 < cubicShellScale K Z :=
  Real.rpow_pos_of_pos hZ _

theorem cubicShellSection_box (a : IntegralContent K) :
    ∃ H : ℝ, 0 < H ∧ ∀ Z : ℝ, 0 < Z → ∀ p, quarticShellSlice a Z p →
      ∀ v i, ‖(cubicShellSection p (cubicShellScale K Z) v).coordinates i‖ ≤ H*cubicShellScale K Z := by
  obtain ⟨C,hC,h⟩ := quarticShellSlice_scale a
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro Z hZ p hp v i
  let s := cubicShellScale K Z
  let c := quarticArchReal v s
  have hs := cubicShellScale_pos (K:=K) Z hZ
  have hc : ‖c‖ = s := (quarticArchReal_norm v s).trans (abs_of_pos hs)
  have h₂ : archQuarticScale K Z = s^2 := by
    unfold s archQuarticScale cubicShellScale
    rw [←Real.rpow_mul_natCast hZ.le]
    congr 1
    push_cast
    ring
  obtain ⟨hA,hB⟩ := h Z hZ p hp v
  rw [h₂,←pow_mul] at hA hB
  have ha : ‖archCompletionOfMixed v p.1 / c^4‖ ≤ C := by
    rw [norm_div,norm_pow,hc,div_le_iff₀ (pow_pos hs 4)]
    exact hA
  have hb : ‖archCompletionOfMixed v p.2 / c^6‖ ≤ C := by
    rw [norm_div,norm_pow,hc,div_le_iff₀ (pow_pos hs 6)]
    exact hB
  rw [cubicShellSection,TernaryCubic.coordinates_ofCoordinates]
  change ‖c * _‖ ≤ _ * s
  rw [norm_mul,hc,mul_comm]
  apply mul_le_mul_of_nonneg_right _ hs.le
  have hC' : 0 ≤ max 1 C := zero_le_one.trans (le_max_left _ _)
  change ‖cubicWeierstrassCoordinates (archCompletionOfMixed v p.1 / c^4)
    (archCompletionOfMixed v p.2 / c^6) i‖ ≤ max 1 C
  fin_cases i <;> first
    | exact ha.trans (le_max_right _ _)
    | exact hb.trans (le_max_right _ _)
    | exact (norm_one (α:=v.Completion)).le.trans (le_max_left _ _)
    | exact (norm_neg (1:v.Completion)).le.trans ((norm_one (α:=v.Completion)).le.trans (le_max_left _ _))
    | exact (norm_zero (E:=v.Completion)).le.trans hC'

theorem cubicShellSection_invariants (p : ArchPair K) (s : ℝ) (hs : 0 < s) (v : InfinitePlace K) :
    let f := cubicShellSection p s v
    ternaryCubicExplicitInvariantPair.evalA f.coordinates = 6^4 * archCompletionOfMixed v p.1 ∧
      ternaryCubicExplicitInvariantPair.evalB f.coordinates = 6^6 * archCompletionOfMixed v p.2 := by
  let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
  let c := quarticArchReal v s
  have hc : c ≠ 0 := (map_ne_zero _).mpr hs.ne'
  dsimp only [cubicShellSection]
  rw [TernaryCubic.coordinates_ofCoordinates]
  let a := cubicWeierstrassCoordinates (archCompletionOfMixed v p.1 / c^4) (archCompletionOfMixed v p.2 / c^6)
  have he := cubicSection_invariant_values (archCompletionOfMixed v p.1 / c^4) (archCompletionOfMixed v p.2 / c^6)
  change ternaryCubicExplicitInvariantPair.evalA (fun i => c*a i) = _ ∧
    ternaryCubicExplicitInvariantPair.evalB (fun i => c*a i) = _
  rw [(ternaryCubicExplicitInvariant_eval _).1,(ternaryCubicExplicitInvariant_eval _).2,
    ternaryCubic_c4_scale,ternaryCubic_c6_scale]
  rw [(ternaryCubicExplicitInvariant_eval _).1,(ternaryCubicExplicitInvariant_eval _).2] at he
  change -27*ternaryCubic_c4 a = _ ∧ -54*ternaryCubic_c6 a = _ at he
  constructor
  · rw [show -27 * (c^4*ternaryCubic_c4 a) = c^4*(-27*ternaryCubic_c4 a) by ring,he.1]
    field_simp
    ring
  · rw [show -54 * (c^6*ternaryCubic_c6 a) = c^6*(-54*ternaryCubic_c6 a) by ring,he.2]
    field_simp
    ring

end SelmerRank.CubicPoint
