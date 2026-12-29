import SelmerRank.HigherSwanBound

/-! The two invariant valuations at negative j-order, and the
change of their ratio under a change of variables. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
variable (W : WeierstrassCurve (LocalField v))

theorem local_potential_change (C : VariableChange F) :
    (C • W).c₄^3 / (C • W).Δ = W.c₄^3 / W.Δ ∧
      -(C • W).c₆ / (C • W).c₄ = (C.u⁻¹:Fˣ).val^2 * (-W.c₆ / W.c₄) := by
  have hu : (C.u⁻¹:Fˣ).val ≠ 0 := Units.ne_zero _
  rw [variableChange_Δ,variableChange_c₄,variableChange_c₆]
  constructor <;> field_simp

theorem local_potential_invariants (hW : W.Δ ≠ 0) (h : 1 < w (W.c₄^3/W.Δ)) :
    W.c₄ ≠ 0 ∧ W.c₆ ≠ 0 ∧ w W.c₆^2 = w W.c₄^3 ∧ w W.Δ < w W.c₄^3 := by
  rw [map_div₀,map_pow,lt_div_iff₀ ((w).pos_iff.mpr hW),one_mul] at h
  have h₄ : W.c₄ ≠ 0 := (w).ne_zero_iff.mp (by
    intro he
    rw [he,zero_pow (by decide : 3 ≠ 0)] at h
    exact h.not_ge zero_le)
  have h₀ : w (1728:F) ≤ 1 := (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.integers K v).map_le_one (1728:A)
  have hh : w (1728*W.Δ) < w (W.c₄^3) := by
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_left zero_le h₀).trans_lt h
  have he : w W.c₆^2 = w W.c₄^3 := by
    rw [←map_pow,←map_pow,show W.c₆ ^ 2 = W.c₄ ^ 3 + (-(1728*W.Δ)) by rw [W.c_relation]; ring]
    exact (w).map_add_eq_of_lt_left (by rw [(w).map_neg]; exact hh)
  have h₆ : W.c₆ ≠ 0 := by
    intro hz
    rw [hz,map_zero,zero_pow (by decide : 2 ≠ 0)] at he
    exact (pow_ne_zero 3 ((w).ne_zero_iff.mpr h₄)) he.symm
  exact ⟨h₄,h₆,he,h⟩

theorem local_potential_orders (hW : W.Δ ≠ 0) (h : 1 < w (W.c₄^3/W.Δ)) :
    ∃ n : ℤ, w W.c₄ = WithZero.exp (-2*n) ∧ w W.c₆ = WithZero.exp (-3*n) ∧
      w (-W.c₆/W.c₄) = WithZero.exp (-n) ∧ w W.Δ < WithZero.exp (-6*n) := by
  obtain ⟨h₄,h₆,he,hd⟩ := local_potential_invariants v W hW h
  rw [←WithZero.exp_log ((w).ne_zero_iff.mpr h₄),←WithZero.exp_log ((w).ne_zero_iff.mpr h₆),
    ←WithZero.exp_nsmul,←WithZero.exp_nsmul,WithZero.exp_injective.eq_iff,nsmul_eq_mul,nsmul_eq_mul] at he
  let n := - (w W.c₄).log / 2
  have hu : w W.c₄ = WithZero.exp (-2*n) := by
    rw [←WithZero.exp_log ((w).ne_zero_iff.mpr h₄)]
    congr 1
    dsimp [n]
    omega
  have hv : w W.c₆ = WithZero.exp (-3*n) := by
    rw [←WithZero.exp_log ((w).ne_zero_iff.mpr h₆)]
    congr 1
    dsimp [n]
    omega
  refine ⟨n,hu,hv,?_,?_⟩
  · rw [map_div₀,(w).map_neg,hu,hv,←WithZero.exp_sub]
    congr 1
    omega
  · rw [hu,←WithZero.exp_nsmul,nsmul_eq_mul] at hd
    convert hd using 2
    ring

end SelmerRank.HigherRecord

