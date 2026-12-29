import SelmerRank.CubicUpperReduction
import SelmerRank.QuarticAdelicUpperProduct

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem cubicAdelicDiagonal_upper_apply (s t : Kˣ) (b c d : K) (v : FinitePrime K) :
    cubicAdelicDiagonal (cubicUpperPGL s t b c d) v =
      cubicUpperPGL (Units.map (algebraMap K (LocalField v)).toMonoidHom s)
        (Units.map (algebraMap K (LocalField v)).toMonoidHom t)
        (algebraMap K (LocalField v) b) (algebraMap K (LocalField v) c)
        (algebraMap K (LocalField v) d) := by
  rw [cubicAdelicDiagonal_apply,cubicUpperPGL,rationalCubicLocalMap_mk]
  congr 2
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cubicUpperGL]

variable (s t : ∀ v : FinitePrime K, (LocalField v)ˣ)
    (b c d : ∀ v : FinitePrime K, LocalField v)

theorem cubicUpper_shifts (h : ∀ᶠ v in cofinite, s v = 1 ∧ t v = 1 ∧ b v = 0 ∧ c v = 0 ∧ d v = 0) :
    ∃ x y z : K, ∀ v : FinitePrime K,
      let φ := algebraMap K (LocalField v)
      localValuation v ((b v - φ x * (t v : LocalField v)) / (s v : LocalField v)) ≤ 1 ∧
      localValuation v ((d v - φ y) / (t v : LocalField v)) ≤ 1 ∧
      localValuation v ((c v - φ x * d v - φ z) / (s v : LocalField v)) ≤ 1 := by
  obtain ⟨x,hx⟩ := localUpper_approximation (fun v => s v / t v)
    (fun v => b v / (t v : LocalField v)) (h.mono fun v hv => by simp [hv.1,hv.2.1,hv.2.2.1])
  obtain ⟨y,hy⟩ := localUpper_approximation t d (h.mono fun _ hv => ⟨hv.2.1,hv.2.2.2.2⟩)
  obtain ⟨z,hz⟩ := localUpper_approximation s (fun v => c v - algebraMap K (LocalField v) x * d v)
    (h.mono fun v hv => by simp [hv.1,hv.2.2.2.1,hv.2.2.2.2])
  refine ⟨x,y,z,fun v => ⟨?_,hy v,hz v⟩⟩
  have he := hx v
  rw [Units.val_div_eq_div_val, show b v / (t v : LocalField v) - algebraMap K (LocalField v) x =
    (b v - algebraMap K (LocalField v) x * (t v : LocalField v)) / (t v : LocalField v) by
      rw [sub_div,mul_div_cancel_right₀ _ (t v).ne_zero], div_div_div_cancel_right₀ (t v).ne_zero] at he
  exact he

/-- The central coordinate requires the cross term of the two simple shifts. -/
theorem cubicUpper_shift_factor {F : Type} [Field F] (p q : Fˣ) (a e f x y z : F) :
    cubicUpperPGL p q a e f =
      cubicUpperPGL 1 1 ((a-x*q.val)/p.val) ((e-x*f-z)/p.val) ((f-y)/q.val) *
        cubicUpperPGL p q 0 0 0 * cubicUpperPGL 1 1 x (z+x*y) y := by
  rw [cubicUpperPGL_mul,cubicUpperPGL_mul]
  simp [mul_div_cancel₀]
  congr 1
  ring

theorem cubicUpper_remove_shifts
    (h : ∀ᶠ v in cofinite, s v = 1 ∧ t v = 1 ∧ b v = 0 ∧ c v = 0 ∧ d v = 0) :
    ∃ g : (PGL(Fin 3,K))ᵐᵒᵖ, ∀ v : FinitePrime K, ∃ u ∈ localCubicU v,
      cubicUpperPGL (s v) (t v) (b v) (c v) (d v) =
        u * cubicUpperPGL (s v) (t v) 0 0 0 * cubicAdelicDiagonal g v := by
  obtain ⟨x,y,z,hxyz⟩ := cubicUpper_shifts s t b c d h
  refine ⟨cubicUpperPGL 1 1 x (z+x*y) y,fun v => ?_⟩
  let φ := algebraMap K (LocalField v)
  obtain ⟨hx,hy,hz⟩ := hxyz v
  refine ⟨_,localCubicUpper_mem v 1 1 _ _ _ (by simp) (by simp) hx hz hy,?_⟩
  rw [cubicAdelicDiagonal_upper_apply,map_add,map_mul]
  exact cubicUpper_shift_factor (s v) (t v) (b v) (c v) (d v) (φ x) (φ y) (φ z)

end SelmerRank
