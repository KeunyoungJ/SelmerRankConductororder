import SelmerRank.HigherContragradient

/-! Lower triangular matrices in the two determinant blocks.
The norm bound on the strict lower entries persists under the
discrete torus conjugations. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherSiegel
open HigherUnipotent
variable {F : Type} [Field F] {n : ℕ}

def lowerGroup (n : ℕ) (F : Type) [Field F] : Subgroup (GL (Fin n) F) where
  carrier := {g | g.val.BlockTriangular OrderDual.toDual}
  one_mem' := by
    intro i j h
    exact Matrix.one_apply_ne (ne_of_lt h)
  mul_mem' h k := h.mul k
  inv_mem' {g} h := by
    let : Invertible g.val := ⟨(g⁻¹).val,g.inv_val,g.val_inv⟩
    change ((g⁻¹).val).BlockTriangular OrderDual.toDual
    rw [GeneralLinearGroup.coe_inv]
    exact blockTriangular_inv_of_blockTriangular h

theorem lower_unit (x : Fin n → Fin n → F) : unit x ∈ lowerGroup n F := by
  intro i j h
  change i < j at h
  simp [unit,lower,not_lt.mpr h.le,h.ne]

theorem lower_diagonal (s : Fin n → F) (hs : ∀ i, s i ≠ 0) :
    diagonalGL s hs ∈ lowerGroup n F := by
  intro i j h
  exact diagonal_apply_ne _ (ne_of_lt h)

theorem lower_commutes (g : GL (Fin n) F) (hg : g ∈ lowerGroup n F)
    (hc : ∀ i j, (g⁻¹).val i j = 0 ↔ g.val j i = 0) (s : Fin n → F) (hs : ∀ i, s i ≠ 0) :
    Commute (diagonalGL s hs) g := by
  apply Units.ext
  ext i j
  change (diagonal s * g.val) i j = (g.val * diagonal s) i j
  rw [diagonal_mul,mul_diagonal]
  rcases lt_trichotomy i j with h|h|h
  · rw [show g.val i j = 0 from hg h,mul_zero,zero_mul]
  · rw [h,mul_comm]
  · rw [show g.val i j = 0 from (hc j i).mp ((lowerGroup n F).inv_mem hg h),mul_zero,zero_mul]

variable {K : Type} [Field K]
attribute [local instance] QuarticPGLChart.completionNormed

theorem lower_contract (v : InfinitePlace K) (s : ℕ) (u : Fin n → ℕ)
    (g : GL (Fin (n+1)) v.Completion) (hg : g ∈ lowerGroup _ _)
    (R : ℝ) (hR : ∀ i j, ‖g.val i j‖ ≤ R) :
    ∀ i j, ‖((torus v s u)⁻¹ * g * torus v s u).val i j‖ ≤ R := by
  intro i j
  let a := torus v s u
  let y := a⁻¹ * g * a
  have he : power v (HigherUnipotent.trace s u i) * y.val i j =
      g.val i j * power v (HigherUnipotent.trace s u j) := by
    have h : a.val * y.val = g.val * a.val := by
      rw [←GeneralLinearGroup.coe_mul,←GeneralLinearGroup.coe_mul,show y = _ from rfl,
        ←mul_assoc,mul_inv_cancel_left]
    have hh := congrArg (fun m => m i j) h
    let d := fun k => power v (HigherUnipotent.trace s u k)
    change (diagonal d * y.val) i j = (g.val * diagonal d) i j at hh
    rw [diagonal_mul,mul_diagonal] at hh
    exact hh
  change ‖y.val i j‖ ≤ R
  by_cases hij : i < j
  · have hz : g.val i j = 0 := hg hij
    rw [hz,zero_mul] at he
    rw [(mul_eq_zero.mp he).resolve_left (power_ne _ _),norm_zero]
    exact (norm_nonneg _).trans (hR i j)
  have hle : HigherUnipotent.trace s u j ≤ HigherUnipotent.trace s u i := by
    rw [←sub_nonneg,trace_diff]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (Int.ofNat_le.mpr (exponent_mono u (le_of_not_gt hij))))
  have hpow : ‖power v (HigherUnipotent.trace s u j)‖ ≤ ‖power v (HigherUnipotent.trace s u i)‖ := by
    simp only [power,quarticArchReal_norm,abs_of_pos (by positivity : 0 < (4:ℝ)^HigherUnipotent.trace s u j),
      abs_of_pos (by positivity : 0 < (4:ℝ)^HigherUnipotent.trace s u i)]
    exact zpow_le_zpow_right₀ (by norm_num) hle
  apply (le_of_mul_le_mul_left _ (norm_pos_iff.mpr (power_ne v (HigherUnipotent.trace s u i))))
  rw [←norm_mul,he,norm_mul,mul_comm]
  exact mul_le_mul hpow (hR i j) (norm_nonneg _) (norm_nonneg _)

end SelmerRank.HigherSiegel
