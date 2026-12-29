import SelmerRank.HigherHilbertSplit

/-! The induced map from the global quadratic field to a nonsplit local field. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

variable {K F : Type} [Field K] [Field F] [CharZero K] [CharZero F]
    (d : Kˣ) (h : ∀ x : K, x^2 ≠ d.val) (j : K →+* F)
    (h' : ∀ x : F, x^2 ≠ (Units.map j.toMonoidHom d).val)
    (σ : QuadraticField d h ≃ₐ[K] QuadraticField d h) (hσ : σ ≠ 1)
    (ρ : QuadraticField (Units.map j.toMonoidHom d) h' ≃ₐ[F]
      QuadraticField (Units.map j.toMonoidHom d) h') (hρ : ρ ≠ 1)
local notation "L" => QuadraticField d h
local notation "δ" => Units.map j.toMonoidHom d
local notation "E" => QuadraticField δ h'
local notation "i" => algebraMap K L
local notation "u" => algebraMap F E
local notation "r" => quadraticRoot d h
local notation "z" => quadraticRoot δ h'

omit [CharZero K] [CharZero F] in
theorem quadratic_lift_root : (quadraticPolynomial d).eval₂ ((u).comp j) z = 0 := by
  rw [quadraticPolynomial,Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
    Polynomial.eval₂_C,sub_eq_zero]
  exact quadraticRoot_sq δ h'

def quadraticLift : L →+* E := AdjoinRoot.lift ((u).comp j) z (quadratic_lift_root d j h')

local notation "g" => quadraticLift d h j h'

omit [CharZero K] [CharZero F] in
theorem quadratic_lift_base (x : K) : g (i x) = u (j x) := by
  simp [quadraticLift]

omit [CharZero K] [CharZero F] in
theorem quadratic_lift_generator : g r = z := AdjoinRoot.lift_root (quadratic_lift_root d j h')

omit [CharZero F] in
include hσ hρ in
theorem quadratic_lift_action (x : L) : g (σ x) = ρ (g x) := by
  obtain ⟨a,b,ha,hb⟩ := hilbert_coordinates d h σ hσ x
  rw [hb,ha,map_sub,map_add,map_mul,
    quadratic_lift_base,quadratic_lift_base,quadratic_lift_generator,map_add,map_mul,ρ.commutes,ρ.commutes,
    quadraticRoot_aut_neg δ h' ρ hρ,mul_neg,sub_eq_add_neg]

def quadraticUnitLift : Lˣ →* Eˣ := Units.map (g).toMonoidHom

include hσ hρ in
theorem quadratic_lift_norm (x : Lˣ) :
    quadraticNormValue δ h' ρ hρ (quadraticUnitLift d h j h' x) =
      Units.map j.toMonoidHom (quadraticNormValue d h σ hσ x) := by
  apply quadratic_base_injective δ h'
  rw [quadratic_norm_value δ h' ρ hρ]
  apply Units.ext
  change g x.val * ρ (g x.val) = u (j ((quadraticNormValue d h σ hσ x).val))
  rw [←quadratic_lift_action d h j h' σ hσ ρ hρ,←map_mul,←quadratic_lift_base d h j h']
  exact congrArg g (congrArg Units.val (quadratic_norm_value d h σ hσ x).symm)

end SelmerRank.HigherRecord

