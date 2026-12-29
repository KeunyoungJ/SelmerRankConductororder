import SelmerRank.HigherHilbertFactor
import SelmerRank.HigherHilbertArchSign

/-! The valuation of the local norm descends through the trace quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField Subgroup
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] [CharZero F] (d : Fˣ) (h : ∀ x : F, x^2 ≠ d.val)
    (σ : QuadraticField d h ≃ₐ[F] QuadraticField d h) (hσ : σ ≠ 1)
local notation "E" => QuadraticField d h
local notation "j" => Units.map (RingHom.toMonoidHom (algebraMap F E))

omit [CharZero F] in
theorem quadratic_base_injective : Function.Injective j :=
  fun _ _ he => Units.ext ((algebraMap F E).injective (congrArg Units.val he))

include hσ in
theorem quadratic_norm_in_base (x : Eˣ) :
    hilbertNorm d h σ x ∈ (j).range := by
  have hx := hilbert_norm_fixed d h σ hσ ⟨x,rfl⟩
  obtain ⟨a,ha⟩ := hilbert_fixed_field d h σ hσ (hilbertNorm d h σ x).val
    ((div_eq_one_iff_eq (hilbertNorm d h σ x).ne_zero).mp
      ((hilbert_diff_value _ _ _ _).symm.trans (congrArg Units.val hx)))
  exact ⟨Units.mk0 a (fun e => (hilbertNorm d h σ x).ne_zero (ha.symm.trans (by rw [e,map_zero]))),
    Units.ext ha⟩

include hσ in
def quadraticNormValue : Eˣ →* Fˣ :=
  (MonoidHom.ofInjective (quadratic_base_injective d h)).symm.toMonoidHom.comp
    ((hilbertNorm d h σ).codRestrict (j).range (quadratic_norm_in_base d h σ hσ))

include hσ in
theorem quadratic_norm_value (x : Eˣ) :
    j (quadraticNormValue d h σ hσ x) = hilbertNorm d h σ x :=
  congrArg Subtype.val ((MonoidHom.ofInjective (quadratic_base_injective d h)).apply_symm_apply
    ((hilbertNorm d h σ).codRestrict (j).range (quadratic_norm_in_base d h σ hσ) x))

include hσ in
theorem quadratic_norm_base (x : Fˣ) :
    quadraticNormValue d h σ hσ (j x) = x^2 := by
  apply quadratic_base_injective d h
  rw [quadratic_norm_value,map_pow]
  apply Units.ext
  change algebraMap F E x.val * σ (algebraMap F E x.val) = _
  rw [σ.commutes,Units.val_pow_eq_pow_val,pow_two]
  rfl

include hσ in
theorem quadratic_norm_value_range :
    (quadraticNormValue d h σ hσ).range = quadraticNorms d := by
  ext x
  rw [←quadratic_norm_local d h σ hσ x]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,(quadratic_norm_value d h σ hσ z).symm⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,quadratic_base_injective d h ((quadratic_norm_value d h σ hσ z).trans hz)⟩

end SelmerRank.HigherRecord

