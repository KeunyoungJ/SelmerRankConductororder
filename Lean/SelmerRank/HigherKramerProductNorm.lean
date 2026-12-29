import SelmerRank.HigherKramerLineProduct
import SelmerRank.HigherHilbertExtension
import SelmerRank.HigherKramerNorm

/-! The difference from a rational root at an affine norm point
is itself a multiplicative norm unless it vanishes. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] [CharZero F] (d : Fˣ) (h : ∀ z : F, z^2 ≠ d.val)
local notation "L" => QuadraticField d h
local notation "i" => algebraMap F L
variable (σ : QuadraticField d h ≃ₐ[F] QuadraticField d h) (hσ : σ ≠ 1)

include hσ in
theorem kramer_line_norm (x r z : L) (u : F) (hu : u ≠ 0)
    (hx : x ≠ r) (hr : σ r = r) (hz : σ z = z)
    (he : z^2 = (x-r)*(σ x-r)*i u) :
    Units.mk0 u hu ∈ quadraticNorms d := by
  obtain ⟨a,b,h₁,h₂⟩ := hilbert_coordinates d h σ hσ (x-r)
  obtain ⟨c,hc⟩ := hilbert_fixed_field d h σ hσ z hz
  have ht : (x-r)*(σ x-r) = i (a^2-d.val*b^2) := by
    rw [show σ x-r = σ (x-r) by rw [map_sub,hr],h₂,h₁,map_sub,map_mul,map_pow,map_pow,←quadraticRoot_sq]
    ring
  have hn : a^2-d.val*b^2 ≠ 0 := by
    intro e
    rw [e,map_zero] at ht
    exact (mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr (fun ho => hx (σ.injective (ho.trans hr.symm))))) ht
  have he' : c^2 = (a^2-d.val*b^2)*u := (i).injective (by rw [map_pow,map_mul,hc,←ht,he])
  let m := Units.mk0 (a^2-d.val*b^2) hn
  have hm : m ∈ quadraticNorms d := ⟨a,b,rfl⟩
  apply ((quadraticNorms d).mul_mem_cancel_left hm).mp
  have hc' : c ≠ 0 := fun e => (mul_ne_zero hn hu) (by rw [←he',e]; simp)
  have hh : m * Units.mk0 u hu = (Units.mk0 c hc')^2 := Units.ext he'.symm
  rw [hh]
  exact square_mem_quadraticNorms _ _

end SelmerRank.HigherRecord

