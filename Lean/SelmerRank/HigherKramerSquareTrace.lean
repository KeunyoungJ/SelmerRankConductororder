import SelmerRank.HigherKramerProductNorm

/-! A fixed line evaluation and a square root of one
conjugate factor descend to a square of the third factor. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] [CharZero F] (d : Fˣ) (h : ∀ z : F, z^2 ≠ d.val)
local notation "L" => QuadraticField d h
local notation "i" => algebraMap F L

theorem kramer_square_trace (σ : L ≃ₐ[F] L) (hσ : σ ≠ 1)
    (x r z : L) (u : F) (hx : x ≠ r) (hr : σ r = r) (hz : σ z = z)
    (he : z^2 = (x-r)*(σ x-r)*i u) (hs : ∃ b : L, b^2 = x-r) :
    ∃ a : F, a^2 = u := by
  obtain ⟨b,hb⟩ := hs
  have hn : b ≠ 0 := fun h' => (sub_ne_zero.mpr hx) (by rw [←hb,h']; simp)
  have hn' := mul_ne_zero hn ((map_ne_zero σ).mpr hn)
  have he' : (z/(b*σ b))^2 = i u := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ hn'),he,mul_pow,hb,←map_pow,hb,map_sub,hr]
    ring
  have hq : σ (z/(b*σ b)) = z/(b*σ b) := by
    rw [map_div₀,hz,map_mul,hilbert_involutive d h σ hσ,mul_comm (σ b)]
  obtain ⟨a,ha⟩ := hilbert_fixed_field d h σ hσ _ hq
  exact ⟨a,(i).injective (by rw [map_pow,ha,he'])⟩

end SelmerRank.HigherRecord

