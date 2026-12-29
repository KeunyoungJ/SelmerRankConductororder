import SelmerRank.HigherSwanFar

/-! The depth of the vertical derivative and a discriminant estimate at a separated flex. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve IsLocalRing Polynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : IntermediateField (LocalField v) (AlgebraicClosure (LocalField v)))
    [FiniteDimensional (LocalField v) L]
local notation "B" => localExtensionIntegers v L
local notation "I" => lowerSubgroup v L 0
local notation "M" => Ideal.jacobson (⊥ : Ideal (localExtensionIntegers v L))
local notation "τ" => localIntegralMap v L
local notation "F" => LocalField v

omit [FiniteDimensional (LocalField v) L] in
theorem swan_flex_product (W : WeierstrassCurve L) (x y z t : L)
    (h : Function.Injective ![x,y,z,t])
    (hr : ∀ i : Fin 4, W.Ψ₃.eval (![x,y,z,t] i) = 0) :
    swanShiftT W x = (x-y)*(x-z)*(x-t) ∧
    swanShiftC W x = (x-y)*(x-z)+(x-z)*(x-t)+(x-y)*(x-t) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have h₃ : (3:L) ≠ 0 := by norm_num
  have he := swan_quartic_factor W h₃ _ h hr
  obtain ⟨h₁,h₂,h₃',_⟩ := swan_quartic_vieta W h₃ x y z t he
  rw [swanShiftT,swanShiftC,←h₁,←h₂,←h₃']
  constructor <;> ring


theorem swan_flex_exact (W : WeierstrassCurve L) (x y z t : B)
    (h : Function.Injective ![x.val,y.val,z.val,t.val])
    (hr : ∀ i : Fin 4, W.Ψ₃.eval (![x.val,y.val,z.val,t.val] i) = 0)
    (r : ℕ) (hx : x-y ∈ M^r) (hy : x-z ∈ M^r) (hz : x-t ∈ M^r)
    (hx' : x-y ∉ M^(r+1)) (hy' : x-z ∉ M^(r+1)) (hz' : x-t ∉ M^(r+1)) :
    ∃ (b c : B), b.val = swanShiftT W x.val ∧ c.val = swanShiftC W x.val ∧
      b ∈ M^(3*r) ∧ b ∉ M^(3*r+1) ∧ c ∈ M^(2*r) := by
  obtain ⟨h₁,h₂⟩ := swan_flex_product v L W x.val y.val z.val t.val h hr
  refine ⟨(x-y)*(x-z)*(x-t),(x-y)*(x-z)+(x-z)*(x-t)+(x-y)*(x-t),
    h₁.symm,h₂.symm,?_,?_,?_⟩
  · rw [show 3*r = (r+r)+r by omega,pow_add,pow_add]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hx hy) hz
  · rw [show 3*r = (r+r)+r by omega]
    exact swan_depth_product v L _ _ _ _ (by rw [pow_add]; exact Ideal.mul_mem_mul hx hy)
      (swan_depth_product v L _ _ _ _ hx hx' hy hy') hz hz'
  · rw [show 2*r = r+r by omega,pow_add]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_mul hx hy) (Ideal.mul_mem_mul hy hz))
      (Ideal.mul_mem_mul hx hz)


omit [FiniteDimensional (LocalField v) L] in
theorem swan_flex_delta_depth (W : WeierstrassCurve L) (x : B) (h : W.Ψ₃.eval x.val = 0)
    (r : ℕ) (b c : B) (hb : b.val = swanShiftT W x.val) (hc : c.val = swanShiftC W x.val)
    (hb₁ : b ∈ M^(3*r)) (hc₁ : c ∈ M^(2*r)) :
    ∃ d : B, d.val = W.Δ ∧ d ∈ M^(6*r) := by
  refine ⟨c^3-27*b^2,?_,?_⟩
  · rw [swan_shift_delta W x.val,h,mul_zero,zero_add,←hb,←hc]
    change c.val^3 - (27:B).val*b.val^2 = _
    rw [show (27:B).val = (27:L) from map_ofNat (Subring.subtype (localExtensionIntegers v L)) 27]
  · apply Ideal.sub_mem
    · rw [show 6*r = (2*r)*3 by omega,pow_mul]
      exact Ideal.pow_mem_pow hc₁ 3
    · rw [show 6*r = (3*r)*2 by omega,pow_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hb₁ 2)

end SelmerRank.HigherRecord
