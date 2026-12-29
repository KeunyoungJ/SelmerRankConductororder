import SelmerRank.HigherKramerHalfOrder
import SelmerRank.HigherKramerNormUpper
import SelmerRank.HigherKramerNorm
import SelmerRank.HigherHilbertExtension
import SelmerRank.HigherKramerTorsion

/-! The conjugate pair supplies a specified point above the rational
two-torsion point under the trace. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] [CharZero F] (d : Fˣ) (h : ∀ z : F, z^2 ≠ d.val)
local notation "L" => QuadraticField d h
local notation "i" => algebraMap F L
local instance kramerPairPointChar : CharZero L := charZero_of_injective_algebraMap (i).injective

theorem kramer_pair_trace_point (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r : F) (hr : shortRhs W r = 0) (hr' : W.toAffine.Nonsingular r 0)
    (t : F) (ht : t ≠ 0) (he : -3*r^2-4*W.a₄ = d.val*t^2) :
    ∃ s : L, ∃ hs : (W⁄L).toAffine.Nonsingular s 0,
      s = (-i r+i t*quadraticRoot d h)/2 ∧
      ellipticNorm W (.some _ _ hs) = Affine.Point.some r 0 hr' := by
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut d h
  let V := W⁄L
  let : V.IsShortNF := by constructor <;> simp [V,WeierstrassCurve.baseChange]
  let a := i r
  let b := i t * quadraticRoot d h
  let x := (-a+b)/2
  have h₁ : b^2 = -3*a^2-4*V.a₄ := by
    rw [show b = i t * quadraticRoot d h from rfl,mul_pow,quadraticRoot_sq,mul_comm,←map_pow,←map_mul,←he]
    rw [map_sub,map_mul,map_mul,map_neg,map_ofNat,map_pow,map_ofNat]
    rfl
  have h₂ : σ x = (-a-b)/2 := by
    unfold x a b
    rw [map_div₀,map_add,map_neg,map_mul,σ.commutes,σ.commutes,quadraticRoot_aut_neg d h σ hσ,
      mul_neg,←sub_eq_add_neg,map_ofNat]
  have hn : x ≠ σ x := by
    intro e
    have hb : b ≠ 0 := mul_ne_zero ((map_ne_zero i).mpr ht) (quadraticRoot_ne_zero d h)
    rw [h₂] at e
    exact hb (by unfold x at e; linear_combination e)
  have h₃ : x^3+V.a₄*x+V.a₆ = 0 := by
    have h₄ : a^3+V.a₄*a+V.a₆ = 0 := by
      change (i r)^3 + i W.a₄ * i r + i W.a₆ = 0
      rw [←map_pow,←map_mul,←map_add,←map_add,show r^3+W.a₄*r+W.a₆ = 0 from hr,map_zero]
    unfold x
    linear_combination h₄ + ((b-3*a)/8)*h₁
  have hx : V.toAffine.Nonsingular x 0 := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero V.Δ'.ne_zero).mp
    rw [Affine.equation_iff]
    simpa using h₃.symm
  refine ⟨x,hx,rfl,finiteExtensionPointMap_injective («L»:=L) W ?_⟩
  rw [ellipticNorm_map,quadratic_trace_pair W σ hσ (quadraticField_finrank d h)]
  have hx' : V.toAffine.Nonsingular (σ x) 0 := by
    have hw := (Affine.baseChange_nonsingular W.toAffine σ.toAlgHom.injective x 0).mpr hx
    rw [map_zero] at hw
    exact hw
  change Affine.Point.some x 0 hx + Affine.Point.some (σ x) (σ 0)
    ((Affine.baseChange_nonsingular W.toAffine σ.toAlgHom.injective x 0).mpr hx) = _
  rw [show Affine.Point.some (σ x) (σ 0) ((Affine.baseChange_nonsingular W.toAffine σ.toAlgHom.injective x 0).mpr hx) =
      Affine.Point.some (σ x) 0 hx' from (Affine.Point.some.injEq ..).mpr ⟨rfl,map_zero _⟩]
  obtain ⟨_,hs⟩ := shortPoint_add_formula V x 0 _ _ hx hx' hn
  rw [hs]
  have hroot : V.toAffine.Nonsingular (i r) (i 0) := (Affine.baseChange_nonsingular W.toAffine (Algebra.ofId F L).injective r 0).mpr hr'
  change _ = Affine.Point.some (i r) (i 0) hroot
  apply (Affine.Point.some.injEq ..).mpr
  constructor
  · rw [h₂]
    simp [x,a]
    ring
  · simp

end SelmerRank.HigherRecord


