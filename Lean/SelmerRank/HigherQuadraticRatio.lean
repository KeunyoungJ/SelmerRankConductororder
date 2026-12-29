import SelmerRank.HigherQuadraticGlobalUnits

/-! The finite-index identity with the archimedean ramification factor
left in the quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open NumberField Subgroup SelmerRank.CubicNormIndex
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ x : K, x^2 ≠ d.val)
    [NumberField (QuadraticField d h)] (σ : QuadraticField d h ≃ₐ[K] QuadraticField d h) (hσ : σ ≠ 1)
local notation "L" => QuadraticField d h
local notation "N" => hilbertNorm d h σ
local notation "D" => hilbertDiff d h σ
local notation "t" => Finset.card (Finset.filter (InfinitePlace.IsUnramifiedIn L) (Finset.univ : Finset (InfinitePlace K)))ᶜ
variable {B : Type} [CommGroup B] (f : (QuadraticField d h)ˣ →* B) (n δ : B →* B)

include hσ in
theorem quadratic_divisor_ratio (hi : f.range.index ≠ 0)
    (hU : f.ker ≤ (integralUnits L).range)
    (hj : f.ker.relIndex (integralUnits L).range ≠ 0)
    (hs : f.ker.map (Units.map σ.toRingEquiv.toMonoidHom) ≤ f.ker)
    (hn : f.comp N = n.comp f) (hd : f.comp D = δ.comp f)
    (hn' : n.range ≤ δ.ker) (hex' : n.ker = δ.range) :
    2^t * quotientIndex f D n δ = 2 * obstructionIndex f N D n ∧
      0 < obstructionIndex f N D n := by
  have hN := hilbert_norm_fixed d h σ hσ
  have hex := (hilbert_norm_kernel d h σ hσ).symm
  obtain ⟨hu,hr⟩ := quadratic_unit_ratios K d h σ hσ _ hU hj hs
  have hq := ratio f N D n δ hi hn hd hN hn' hex hex'
  have h₀ : unitIndex f.ker D N ≠ 0 := fun he => (mul_ne_zero (by decide : (2:ℕ) ≠ 0) hu) (by rw [hr,he,mul_zero])
  have hq₀ := quotient_pos f N D n δ hi hd hex h₀
  have he : 2^t * quotientIndex f D n δ = 2 * obstructionIndex f N D n := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hu)
    rw [mul_assoc,hq,mul_assoc,mul_comm (obstructionIndex f N D n),←mul_assoc,←hr]
    ac_rfl
  refine ⟨he,Nat.pos_of_ne_zero (fun hz => ?_)⟩
  rw [hz,mul_zero] at he
  exact (mul_pos (by positivity : 0 < 2^t) hq₀).ne' he

end SelmerRank.HigherRecord

