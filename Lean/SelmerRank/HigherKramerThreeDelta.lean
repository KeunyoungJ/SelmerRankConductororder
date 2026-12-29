import SelmerRank.HigherSwanThreeDelta

/-! The alternating product of the three conjugate root differences. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve IsLocalRing Polynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : IntermediateField (LocalField v) (AlgebraicClosure (LocalField v)))

local notation "B" => localExtensionIntegers v L
local notation "I" => lowerSubgroup v L 0
local notation "M" => Ideal.jacobson (⊥ : Ideal (localExtensionIntegers v L))
local notation "τ" => localIntegralMap v L
local notation "F" => LocalField v
local notation "O" => LocalIntegers v

theorem swan_three_alternating (W : WeierstrassCurve F)
    (σ ρ : I) (hσ : σ^3 = 1)
    (x : B) (hn : σ.val x.val ≠ x.val) (hr : swanShiftT (W⁄L) x.val = 0)
    (hf : ρ.val x.val = x.val) :
    ∃ d : B, d.val^2 = (W⁄L).Δ ∧
      (σ*ρ = ρ*σ⁻¹ → τ ρ.val d = -d) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let y := τ σ.val x
  let z := τ σ.val y
  have h (a : B) (ha : swanShiftT (W⁄L) a.val = 0) :
      swanShiftT (W⁄L) (τ σ.val a).val = 0 := by
    have e := congrArg σ.val ha
    simp only [swanShiftT,baseChange,map_b₂,map_b₄,map_b₆,map_mul,map_pow,map_add,
      map_ofNat,map_zero,AlgEquiv.commutes] at e ⊢
    exact e
  obtain ⟨h₁,h₂,_,_⟩ := swan_three_conjugates v L σ hσ x hn 0 (by simp)
  refine ⟨4*((y-x)*(z-x)*(y-z)),?_,?_⟩
  · rw [swan_three_discriminant (W⁄L) x.val y.val z.val hr (h x hr) (h y (h x hr)) hn h₁ h₂]
    change ((4:B).val * ((y.val-x.val)*(z.val-x.val)*(y.val-z.val)))^2 = _
    rw [show (4:B).val = (4:L) from map_ofNat (Subring.subtype (localExtensionIntegers v L)) 4]
    ring
  intro hc
  have h₃ : τ ρ.val x = x := Subtype.ext hf
  have hm : ρ*σ = σ⁻¹*ρ := by
    apply mul_left_cancel (a:=σ)
    rw [mul_inv_cancel_left,←mul_assoc,hc,inv_mul_cancel_right]
  have h₄ : τ ρ.val y = z := by
    dsimp only [z,y]
    rw [←swan_integral_mul,←swan_integral_mul,hm,
      show σ⁻¹ = σ*σ by apply inv_eq_of_mul_eq_one_left; rw [←pow_two,←pow_succ,hσ],
      swan_integral_mul,h₃]
  have h₅ : τ ρ.val z = y := by
    dsimp only [z,y]
    rw [←swan_integral_mul,←swan_integral_mul,show ρ*σ*σ = σ*ρ by
      calc
        _ = σ⁻¹*ρ*σ := by rw [hm]
        _ = σ*ρ := by rw [mul_assoc,hm,←mul_assoc,←mul_inv_rev,←pow_two,show (σ^2)⁻¹ = σ by
          apply inv_eq_of_mul_eq_one_left; rw [←pow_succ',hσ]],
      swan_integral_mul,h₃]
  rw [map_mul,map_ofNat,map_mul,map_mul,map_sub,map_sub,map_sub,h₃,h₄,h₅]
  ring

end SelmerRank.HigherRecord

