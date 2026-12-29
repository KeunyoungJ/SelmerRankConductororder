import SelmerRank.HigherOrrProjectiveCompact
import SelmerRank.CubicArchDomain
import SelmerRank.QuarticActualSiegelDomain

/-! Normalize the transposed lower triangular factor at its last
diagonal entry and use the ratios of the positive split diagonal. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open NumberField Matrix MulOpposite
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherRecord
open HigherSiegel CubicSiegel
variable {K F : Type} [Field K] [Field F] {n : ℕ}

theorem projective_rep (g A : GL (Fin n) F) (z : Fˣ)
    (h : ∀ i j, z.val * g.val j i = A.val i j) :
    projectiveTranspose g = op (ProjGenLinGroup.mk A) := by
  apply unop_injective
  apply ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨z,Units.ext (Matrix.ext fun i j => ?_)⟩
  rw [generalLinear_right_scalar_entry]
  exact h i j

theorem lower_projective_two (g : GL (Fin 2) F) (hg : g ∈ lowerGroup 2 F) :
    ∃ (u : Fˣ) (b : F), projectiveTranspose g = quarticUpperPGL u b := by
  have h : g.val.IsLowerTriangular := hg
  let u (i : Fin 2) := Units.mk0 _ (h.det_ne_zero_iff.mp g.det_ne_zero i)
  let z := (u 1)⁻¹
  refine ⟨u 0 * z,z.val * g.val 1 0,projective_rep g _ z ?_⟩
  intro i j
  have h₀ : g.val 0 1 = 0 := h (by decide)
  have hn : g.val 1 1 ≠ 0 := h.det_ne_zero_iff.mp g.det_ne_zero 1
  fin_cases i <;> fin_cases j <;> simp [quarticUpperGL,z,u,h₀,hn,mul_comm]
  exact mul_comm _ _

theorem lower_projective_three (g : GL (Fin 3) F) (hg : g ∈ lowerGroup 3 F) :
    ∃ (u w : Fˣ) (a b c : F), projectiveTranspose g = upper u w a b c := by
  have h : g.val.IsLowerTriangular := hg
  let u (i : Fin 3) := Units.mk0 _ (h.det_ne_zero_iff.mp g.det_ne_zero i)
  let z := (u 2)⁻¹
  refine ⟨u 0 * z,u 1 * z,z.val * g.val 1 0,z.val * g.val 2 1,z.val * g.val 2 0,
    projective_rep g _ z ?_⟩
  intro i j
  have h₀ : g.val 0 1 = 0 := h (by decide)
  have h₁ : g.val 0 2 = 0 := h (by decide)
  have h₂ : g.val 1 2 = 0 := h (by decide)
  have hn : g.val 2 2 ≠ 0 := h.det_ne_zero_iff.mp g.det_ne_zero 2
  fin_cases i <;> fin_cases j <;> simp [upperGL,z,u,h₀,h₁,h₂,hn,mul_comm]


theorem split_projective_two [NumberField K] (v : InfinitePlace K) (r : Fin 2 → ℝ) (hr : ∀ i, 0 < r i) :
    projectiveTranspose (orrDiagonal v r hr) = quarticArchSplit (r 1 / r 0) v := by
  let e := quarticArchReal v
  have hn (i : Fin 2) : e (r i) ≠ 0 := (map_ne_zero_iff _ e.injective).mpr (hr i).ne'
  apply projective_rep _ _ (quarticNonzeroUnit (e (r 1)))⁻¹
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [orrDiagonal,HigherUnipotent.diagonalGL,quarticUpperGL,Units.val_inv_eq_inv_val,
      quarticNonzeroUnit_val,hn,←show e = quarticArchReal v from rfl,div_eq_mul_inv,mul_comm]

theorem split_projective_three (v : InfinitePlace K) (r : Fin 3 → ℝ) (hr : ∀ i, 0 < r i) :
    projectiveTranspose (orrDiagonal v r hr) = splitArch (r 1 / r 0) (r 2 / r 1) v := by
  let e := quarticArchReal v
  have hn (i : Fin 3) : e (r i) ≠ 0 := (map_ne_zero_iff _ e.injective).mpr (hr i).ne'
  apply projective_rep _ _ (rootUnit v (r 0))⁻¹
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [orrDiagonal,HigherUnipotent.diagonalGL,splitGL,rootUnit,Units.val_inv_eq_inv_val,
      quarticNonzeroUnit_val,hn,←show e = quarticArchReal v from rfl,div_eq_mul_inv,mul_comm]
  field_simp [hn]

end SelmerRank.HigherRecord
