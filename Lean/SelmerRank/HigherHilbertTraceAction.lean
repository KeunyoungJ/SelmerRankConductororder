import SelmerRank.HigherHilbertLocalFactor
import SelmerRank.HigherHilbertDivisorExact

/-! The involution on the trace quotient and its invariant order. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField Subgroup
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (d : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ d.val)
    (σ : QuadraticField d h ≃ₐ[LocalField v] QuadraticField d h) (hσ : σ ≠ 1)
    (hd : localValuation v d.val ≤ 1) (n : ℕ) (hn : localNatOrder v (2:LocalIntegers v) < n)
local notation "F" => LocalField v
local notation "E" => QuadraticField d h
local notation "i" => algebraMap F E
local notation "j" => Units.map (RingHom.toMonoidHom (algebraMap F E))
local notation "U" => hilbertTrace v d h hd n hn
local notation "N" => quadraticNormValue d h σ hσ
local notation "w" => localValuation v
local notation "e" => localNatOrder v (2:LocalIntegers v)
local notation "π" => (j) (finiteUnitsMap v (globalUniformizer v))

local notation "Q" => Eˣ ⧸ U
local notation "q" => QuotientGroup.mk' U
local instance (priority := high) traceGroup : Group Q := (inferInstance : CommGroup Q).toGroup

include hσ in
def traceAction (hm : 2*e ≤ n) : Q →* Q :=
  { toFun := fun x => traceDiff v d h σ hσ hd n hn hm x * x
    map_one' := by rw [map_one,mul_one]
    map_mul' := by
      intro x y
      rw [map_mul,mul_assoc,mul_assoc,mul_left_comm _ x] }

include hσ in
theorem trace_action_apply (hm : 2*e ≤ n) (x : Eˣ) :
    traceAction v d h σ hσ hd n hn hm (q x) = q (Units.map σ.toRingEquiv.toMonoidHom x) := by
  change q (Units.map σ.toRingEquiv.toMonoidHom x / x) * q x = _
  rw [←map_mul,div_mul_cancel]

include hσ in
theorem trace_action_twice (hm : 2*e ≤ n) :
    Function.Involutive (traceAction v d h σ hσ hd n hn hm) := by
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective U x
  rw [trace_action_apply,trace_action_apply]
  exact congrArg q (Units.ext (hilbert_involutive d h σ hσ y.val))

include hσ in
theorem trace_action_product (hm : 2*e ≤ n) :
    quadraticProduct (traceAction v d h σ hσ hd n hn hm) = traceNorm v d h σ hσ hd n hn := by
  apply MonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective U x
  change q y * traceAction v d h σ hσ hd n hn hm (q y) = q (hilbertNorm d h σ y)
  rw [trace_action_apply,←map_mul]
  rfl

include hσ in
theorem trace_action_difference (hm : 2*e ≤ n) :
    quadraticDifference (traceAction v d h σ hσ hd n hn hm) = traceDiff v d h σ hσ hd n hn hm :=
  MonoidHom.ext fun x => mul_div_cancel_right _ x

include hσ in
def traceOrder : Q →* Multiplicative ℤ :=
  QuotientGroup.lift U ((localOrder v).comp (N)) (trace_order_zero v d h σ hσ hd n hn)

include hσ in
theorem trace_order_action (hm : 2*e ≤ n) :
    (traceOrder v d h σ hσ hd n hn).comp (traceAction v d h σ hσ hd n hn hm) =
      traceOrder v d h σ hσ hd n hn := by
  apply MonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective U x
  rw [MonoidHom.comp_apply,trace_action_apply]
  change localOrder v ((N) (Units.map σ.toRingEquiv.toMonoidHom y)) = localOrder v ((N) y)
  apply congrArg
  apply quadratic_base_injective d h
  rw [quadratic_norm_value,quadratic_norm_value]
  change Units.map σ.toRingEquiv.toMonoidHom y * Units.map σ.toRingEquiv.toMonoidHom
    (Units.map σ.toRingEquiv.toMonoidHom y) = y * Units.map σ.toRingEquiv.toMonoidHom y
  rw [show Units.map σ.toRingEquiv.toMonoidHom (Units.map σ.toRingEquiv.toMonoidHom y) = y from
    Units.ext (hilbert_involutive d h σ hσ y.val),mul_comm]

end SelmerRank.HigherRecord

