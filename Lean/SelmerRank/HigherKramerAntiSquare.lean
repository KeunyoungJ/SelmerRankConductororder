import SelmerRank.HigherHilbertExtension

/-! A nonzero anti-invariant element cannot be a square when
the quadratic parameter has odd valuation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerAntiChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_anti_square (d : Kˣ) (he : ordPrime K v d = 1)
    (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (x : F) (hx : x ≠ 0) :
    ∀ z : QuadraticField (finiteUnitsMap v d) h,
      z^2 ≠ algebraMap F _ x * quadraticRoot (finiteUnitsMap v d) h := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let i := algebraMap F L
  let r := quadraticRoot a h
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut a h
  intro z hz
  have hn : z ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide)] at hz
    exact mul_ne_zero ((map_ne_zero i).mpr hx) (quadraticRoot_ne_zero a h) hz.symm
  have h₁ : σ (z*σ z) = z*σ z := by
    have ht : σ (σ z) = z := by
      have hu : σ.trans σ = 1 := AlgEquiv.coe_toAlgHom_injective
        (AdjoinRoot.algHom_ext (by
          change σ (σ r) = r
          have hr := show σ r = -r from quadraticRoot_aut_neg a h σ hσ
          rw [hr,map_neg,hr,neg_neg]))
      exact congrArg (fun f : L ≃ₐ[F] L => f z) hu
    rw [map_mul,ht,mul_comm]
  obtain ⟨u,hu⟩ := hilbert_fixed_field a h σ hσ _ h₁
  have hu' : u ≠ 0 := fun e => mul_ne_zero hn ((map_ne_zero σ).mpr hn)
    (by rw [←hu,e,map_zero])
  have h₂ : u^2 = -(x^2*a.val) := i.injective (by
    rw [map_pow,hu,mul_pow,←map_pow,hz,map_mul,σ.commutes,quadraticRoot_aut_neg a h σ hσ,
      map_neg,map_mul,map_pow,←quadraticRoot_sq a h]
    ring)
  have h₃ : w a.val = WithZero.exp (-1) := by
    change w (algebraMap K F d.val) = _
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,he]
  have h₄ : (w (u^2)).log = (w (-(x^2*a.val))).log := congrArg (fun t => (w t).log) h₂
  rw [map_pow,(w).map_neg,map_mul,map_pow,WithZero.log_mul (pow_ne_zero _ ((w).ne_zero_iff.mpr hx))
    ((w).ne_zero_iff.mpr a.ne_zero),WithZero.log_pow,WithZero.log_pow,nsmul_eq_mul,nsmul_eq_mul,h₃,WithZero.log_exp] at h₄
  omega

end SelmerRank.HigherRecord

