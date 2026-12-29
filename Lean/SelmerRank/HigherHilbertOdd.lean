import SelmerRank.HigherHilbertUnit

/-! At an odd-order parameter a unit norm must have square residue. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)
local notation "w" => localValuation v

theorem hilbert_odd_values (d : Kˣ) (h : ¬ (2:ℤ) ∣ ordPrime K v d) (x y : F)
    (ha : w (x^2 - (finiteUnitsMap v d).val*y^2) = 1) :
    w x = 1 ∧ w ((finiteUnitsMap v d).val*y^2) < 1 := by
  let D := (finiteUnitsMap v d).val
  have ho (z : F) (hz : z ≠ 0) : w (D*z^2) ≠ 1 := by
    intro he
    change w (algebraMap K F (d:K)*z^2) = 1 at he
    rw [map_mul,map_pow,localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,
      ←WithZero.exp_log ((w).ne_zero_iff.mpr hz),←WithZero.exp_nsmul,
      ←WithZero.exp_add,←WithZero.exp_zero,WithZero.exp_injective.eq_iff,nsmul_eq_mul] at he
    exact h ⟨(w z).log,by omega⟩
  by_cases hy : y = 0
  · simp [hy] at ha ⊢
    exact ha
  have hn : w (x^2) ≠ w (D*y^2) := by
    intro he
    have hx : x ≠ 0 := by
      intro hz
      rw [hz,zero_pow (by decide),map_zero] at he
      exact ((w).ne_zero_iff.mpr (mul_ne_zero (finiteUnitsMap v d).ne_zero (pow_ne_zero _ hy))) he.symm
    change w (x^2) = w (algebraMap K F (d:K)*y^2) at he
    rw [map_pow,map_mul,map_pow,localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,
      ←WithZero.exp_log ((w).ne_zero_iff.mpr hx),←WithZero.exp_log ((w).ne_zero_iff.mpr hy),
      ←WithZero.exp_nsmul,←WithZero.exp_nsmul,←WithZero.exp_add,WithZero.exp_injective.eq_iff,
      nsmul_eq_mul,nsmul_eq_mul] at he
    exact h ⟨(w y).log - (w x).log,by omega⟩
  change w (x^2 - D*y^2) = 1 at ha
  rw [sub_eq_add_neg,(w).map_add_of_distinct_val (by rw [(w).map_neg]; exact hn),(w).map_neg] at ha
  have h₁ : w (x^2) = 1 := ((max_eq_iff.mp ha).resolve_right (fun e => ho y hy e.1)).1
  exact ⟨by rw [map_pow] at h₁; exact (pow_eq_one_iff_of_nonneg (by simp) (by decide : 2 ≠ 0)).mp h₁,
    lt_of_le_of_ne (le_max_right _ _ |>.trans ha.le) (ho y hy)⟩

theorem hilbert_odd_unit (d : Kˣ) (h : ¬ (2:ℤ) ∣ ordPrime K v d) (a : Fˣ)
    (ha : w a.val = 1) (hn : a ∈ quadraticNorms (finiteUnitsMap v d)) :
    IsSquare (φ ⟨a.val,ha.le⟩) := by
  obtain ⟨x,y,hxy⟩ := hn
  obtain ⟨hx,hy⟩ := hilbert_odd_values v d h x y (hxy.symm ▸ ha)
  let X₀ : A := ⟨x,hx.le⟩
  let Y₀ : A := ⟨(finiteUnitsMap v d).val*y^2,hy.le⟩
  have he : X₀^2 - Y₀ = (⟨a.val,ha.le⟩:A) := Subtype.ext hxy
  have hz : φ Y₀ = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr
    ((Valuation.mem_maximalIdeal_iff (v:=w)).mpr hy)
  rw [←he,map_sub,map_pow,hz,sub_zero]
  exact IsSquare.sq _

theorem hilbert_nonsquare_unit (hv : (6:𝓞 K) ∉ v.asIdeal) :
    ∃ a : Fˣ, ∃ ha : w a.val = 1, ¬ IsSquare (φ ⟨a.val,ha.le⟩) := by
  let : Fintype k := Fintype.ofFinite _
  have h₂ : ringChar k ≠ 2 := by
    intro he
    have he' := CharP.cast_eq_zero k (ringChar k)
    rw [he] at he'
    exact tameResidue_two_ne_zero v hv (by simpa using he')
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare h₂
  obtain ⟨r,hr⟩ := IsLocalRing.residue_surjective (R:=A) z
  have hr' := (localResidue_nonzero_iff_valuation_one v r).mp
    (by rw [hr]; exact fun e => hz (by rw [e]; exact ⟨0,by simp⟩))
  have h₀ : (r:F) ≠ 0 := by intro he; rw [he,map_zero] at hr'; contradiction
  exact ⟨Units.mk0 (r:F) h₀,hr',hr.symm ▸ hz⟩
end SelmerRank.HigherRecord

