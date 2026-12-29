import SelmerRank.HigherKramerOddEvenCore
import SelmerRank.HigherKramerOddEvenDistance
import SelmerRank.HigherKramerEvenPairDimension

/-! Completion of the odd-place norm parity argument when the derivative at the chosen root is smaller than the pair discriminant. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

theorem kramer_odd_even_direct (hC : LocalConductorInput K) : WildEvenPairDimension hC := by
  intro v p a
  let F := LocalField v
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro h hd _ he hv h₂ _ hf r hr ho
  let W := localEquation v p
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  let D := -3*r^2-4*(p.1:F)
  let C := 3*r^2+(p.1:F)
  have hΔ : W.Δ = (4*C)^2*D := by
    rw [show W = localEquation v p from rfl,localEquation_disc,localDiscriminant]
    change -(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2) = _
    rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr]
    unfold C D
    ring
  have hΔ' : (completionOrder v W.Δ : ZMod 2) = 0 := by
    obtain ⟨hC₀,hD₀⟩ := mul_ne_zero_iff.mp (hΔ ▸ (show W.Δ ≠ 0 from hd))
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,completionOrder,hΔ,map_mul,map_pow,
      WithZero.log_mul (by rw [←map_pow]; exact (localValuation v).ne_zero_iff.mpr hC₀) ((localValuation v).ne_zero_iff.mpr hD₀),WithZero.log_pow,nsmul_eq_mul]
    change (2:ℤ) ∣ -(localValuation v D).log at ho
    omega
  rw [show (completionOrder v (localEquation v p).Δ : ZMod 2) = 0 from hΔ',add_zero]
  rcases le_or_gt (localValuation v D) (localValuation v C) with h₁|h₁
  · exact kramer_odd_even_core v hC hv h₂ a he h p hd hf r hr ho h₁
  obtain ⟨s,hs,h₃,h₄⟩ := kramer_odd_even_distance v h₂ W r hr h₁
  have h₅ : localValuation v (-3*s^2-4*W.a₄) ≤ localValuation v (3*s^2+W.a₄) := by
    rw [show 3*s^2+W.a₄ = ((3*s)^2-(-3*s^2-4*W.a₄))/4 by ring,
      map_div₀,kramer_odd_v4 v h₂,div_one,sub_eq_add_neg ((3*s)^2),
      (localValuation v).map_add_eq_of_lt_left (by rw [(localValuation v).map_neg,map_pow]; exact h₃),map_pow]
    exact h₃.le
  exact kramer_odd_even_core v hC hv h₂ a he h p hd hf s hs h₄ h₅

end SelmerRank.HigherRecord
