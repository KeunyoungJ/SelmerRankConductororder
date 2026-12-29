import SelmerRank.HigherShortIntegral
import SelmerRank.HigherInertiaFixed
import SelmerRank.RootTestPrecision

/-! A fixed scaling after the short-form change puts a given equation
in integral short form. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Filter NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField Topology
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
variable (W : WeierstrassCurve (LocalField v))

theorem local_coefficient_scale (x : F) (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, ∀ k ≥ n, w (algebraMap K F (globalUniformizer v:K)^k)^m * w x ≤ 1 := by
  by_cases hx : x = 0
  · exact ⟨0,fun _ _ => by simp [hx]⟩
  refine ⟨(w x).log.toNat,fun k hk => ?_⟩
  have hu : w (algebraMap K F (globalUniformizer v:K)) = WithZero.exp (-1) := by
    simpa using localValuation_uniformizer v 1
  rw [map_pow,hu,←WithZero.exp_nsmul,←WithZero.exp_nsmul,←WithZero.exp_log ((w).ne_zero_iff.mpr hx),
    ←WithZero.exp_add,←WithZero.exp_zero,WithZero.exp_le_exp,nsmul_eq_mul,nsmul_eq_mul]
  have hn : (w x).log ≤ (k:ℤ) := by omega
  have hm' : (1:ℤ) ≤ m := by omega
  nlinarith

theorem local_short_model [W.IsShortNF] :
    ∃ u : Fˣ, ∃ a : A × A, (⟨u,0,0,0⟩ : VariableChange F) • W = localEquation v a := by
  obtain ⟨n,hn⟩ := local_coefficient_scale v W.a₄ 4 (by decide)
  obtain ⟨m,hm⟩ := local_coefficient_scale v W.a₆ 6 (by decide)
  let u := ((Units.map (algebraMap K F).toMonoidHom (globalUniformizer v))^(max n m))⁻¹
  let C : VariableChange F := ⟨u,0,0,0⟩
  have h₄ : w (C • W).a₄ ≤ 1 := by
    rw [variableChange_a₄]
    simpa [C,u,map_mul,map_pow] using hn (max n m) (le_max_left _ _)
  have h₆ : w (C • W).a₆ ≤ 1 := by
    rw [variableChange_a₆]
    simpa [C,u,map_mul,map_pow] using hm (max n m) (le_max_right _ _)
  obtain ⟨a,ha⟩ := (adicCompletionIntegers.integers K v).exists_of_le_one h₄
  obtain ⟨b,hb⟩ := (adicCompletionIntegers.integers K v).exists_of_le_one h₆
  refine ⟨u,⟨a,b⟩,?_⟩
  change C • W = _
  ext1
  · simp [C,variableChange_a₁,localEquation]
  · simp [C,variableChange_a₂,localEquation]
  · simp [C,variableChange_a₃,localEquation]
  · exact ha.symm
  · exact hb.symm

def localRootCoefficients : Fin 5 → F := ![W.a₁,W.a₂,W.a₃,W.a₄,W.a₆]

def localRootEquation (x : Fin 5 → F) : WeierstrassCurve F :=
  ⟨x 0,x 1,x 2,x 3,x 4⟩

def localScaledShort (u : Fˣ) : WeierstrassCurve F :=
  (⟨u,0,0,0⟩ : VariableChange F) • (W.toShortNF • W)

theorem local_scaled_short_spec (u : Fˣ) : (localScaledShort v W u).IsShortNF := by
  constructor <;> simp [localScaledShort,variableChange_a₁,variableChange_a₂,variableChange_a₃]

theorem local_scaled_short_coefficients (u : Fˣ) :
    (localScaledShort v W u).a₄ = (u⁻¹:Fˣ).val^4 * W.c₄ / (-48) ∧
      (localScaledShort v W u).a₆ = (u⁻¹:Fˣ).val^6 * W.c₆ / (-864) := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K F).injective
  let := local_scaled_short_spec v W u
  have h₄ := c₄_of_isShortNF (localScaledShort v W u)
  have h₆ := c₆_of_isShortNF (localScaledShort v W u)
  unfold localScaledShort at h₄ h₆
  rw [variableChange_c₄,variableChange_c₄] at h₄
  rw [variableChange_c₆,variableChange_c₆] at h₆
  have hu : W.toShortNF.u = 1 := by simp [toShortNF,toCharNeTwoNF,VariableChange.mul_def]
  rw [hu,inv_one,Units.val_one,one_pow,one_mul] at h₄ h₆
  constructor
  · apply (eq_div_iff (by norm_num : (-48:F) ≠ 0)).mpr
    exact (mul_comm _ _).trans h₄.symm
  · apply (eq_div_iff (by norm_num : (-864:F) ≠ 0)).mpr
    exact (mul_comm _ _).trans h₆.symm

theorem local_scaled_short_continuous (u : Fˣ) :
    Continuous (fun x => ((localScaledShort v (localRootEquation v x) u).a₄,
      (localScaledShort v (localRootEquation v x) u).a₆)) := by
  simp_rw [(local_scaled_short_coefficients v _ u).1,(local_scaled_short_coefficients v _ u).2]
  unfold c₄ c₆ b₂ b₄ b₆ localRootEquation
  fun_prop

theorem local_val_norm_small (r : ℝ) (hr : 0 < r) :
    ∃ n : ℕ, ∀ x : F, w x ≤ residueThreshold n → ‖x‖ < r := by
  let z := algebraMap K F (globalUniformizer v:K)
  have hz : w z = WithZero.exp (-1) := by simpa [z] using localValuation_uniformizer v 1
  have h₁ : ‖z‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff]
    change w z < 1
    rw [hz,←WithZero.exp_zero,WithZero.exp_lt_exp]
    norm_num
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hr h₁
  refine ⟨n,fun x hx => ?_⟩
  have h : ‖x‖ ≤ ‖z^n‖ := by
    apply (div_le_one (norm_pos_iff.mpr (pow_ne_zero n (show z ≠ 0 from
      _root_.map_ne_zero _ |>.mpr (Units.ne_zero _))))).mp
    rw [←norm_div,Valued.toNormedField.norm_le_one_iff]
    change w (x/z^n) ≤ 1
    have hz' : 0 < w z := hz ▸ WithZero.exp_pos
    rw [map_div₀,map_pow,div_le_iff₀ (pow_pos hz' n),one_mul,hz,←WithZero.exp_nsmul,nsmul_eq_mul]
    simpa [residueThreshold] using hx
  rw [norm_pow] at h
  exact h.trans_lt hn

theorem local_norm_val_small (n : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ x : F, ‖x‖ < r →
    w x ≤ residueThreshold n := by
  let z := algebraMap K F ((globalUniformizer v)^(n:ℤ) : Kˣ)
  have hz : z ≠ 0 := _root_.map_ne_zero _ |>.mpr (Units.ne_zero _)
  refine ⟨‖z‖,norm_pos_iff.mpr hz,fun x hx => ?_⟩
  have hd : ‖x/z‖ ≤ 1 := by
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hz)).mpr hx.le
  rw [Valued.toNormedField.norm_le_one_iff] at hd
  change w (x/z) ≤ 1 at hd
  rw [map_div₀,div_le_iff₀ ((w).pos_iff.mpr hz),one_mul] at hd
  exact hd.trans_eq (localValuation_uniformizer v _)

theorem local_scaled_short_close (u : Fˣ) (m : ℕ) :
    ∃ n : ℕ, ∀ V : WeierstrassCurve F, (∀ i, w (localRootCoefficients v V i -
      localRootCoefficients v W i) ≤ residueThreshold n) →
      w ((localScaledShort v V u).a₄-(localScaledShort v W u).a₄) ≤ residueThreshold m ∧
      w ((localScaledShort v V u).a₆-(localScaledShort v W u).a₆) ≤ residueThreshold m := by
  obtain ⟨r,hr,hr'⟩ := local_norm_val_small v m
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp ((local_scaled_short_continuous v u).continuousAt
    (x:=localRootCoefficients v W)) r hr
  obtain ⟨n,hn⟩ := local_val_norm_small v δ hδ
  refine ⟨n,fun V hV => ?_⟩
  have h := hδ' (show dist (localRootCoefficients v V) (localRootCoefficients v W) < δ from
    (dist_pi_lt_iff hδ).mpr fun i => by rw [dist_eq_norm]; exact hn _ (hV i))
  rw [Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_eq_norm] at h
  exact ⟨hr' _ h.1,hr' _ h.2⟩

end SelmerRank.HigherRecord

