import SelmerRank.HigherKramerRootLift
import SelmerRank.TameResidueField
import SelmerRank.QuarticSmoothAffineChart

/-! A short cubic with no local root at a tame place has
discriminant order twice the order of its constant coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A
local notation "w" => localValuation v

theorem kramer_nonroot_bound (a b : F) (h : ∀ x : F, x^3 + a*x + b ≠ 0) :
    w a ^ 3 ≤ w b ^ 2 := by
  have hb : b ≠ 0 := fun hz => h 0 (by simp [hz])
  by_contra! he
  have ha : a ≠ 0 := fun hz => he.not_ge (by simp [hz])
  have hu : w (b^2/a^3) < 1 := by
    rw [map_div₀,map_pow,map_pow,div_lt_iff₀ (pow_pos ((w).pos_iff.mpr ha) 3),one_mul]
    exact he
  let z : A := ⟨b^2/a^3,hu.le⟩
  have hz : φ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr
    ((Valuation.mem_maximalIdeal_iff (v:=w)).mpr hu)
  obtain ⟨x,hx⟩ := kramer_cubic_lift v z 1 1 (-1) (by simp [hz]) (by simp [hz])
  apply h (b/a*x)
  change b^2/a^3*x^3+1*x+1 = 0 at hx
  field_simp at hx ⊢
  linear_combination b*hx

theorem kramer_nonroot_disc (hv : (6:𝓞 K) ∉ v.asIdeal) (a b : F)
    (h : ∀ x : F, x^3 + a*x + b ≠ 0) :
    w (4*a^3+27*b^2) = w b ^ 2 := by
  have hb : b ≠ 0 := fun hz => h 0 (by simp [hz])
  obtain ⟨_,h₄,h₂₇⟩ := localTame_constants v hv
  rcases (kramer_nonroot_bound v a b h).lt_or_eq with hl|he
  · rw [add_comm,(w).map_add_eq_of_lt_left (by rw [map_mul,map_mul,map_pow,map_pow,h₄,h₂₇,one_mul,one_mul]; exact hl),
      map_mul,h₂₇,one_mul,map_pow]
  have ha : a ≠ 0 := fun hz => (pow_ne_zero 2 ((w).ne_zero_iff.mpr hb)) (by rw [←he,hz,map_zero]; simp)
  let z := a^3/b^2
  have hz : w z = 1 := by rw [show z = a^3/b^2 from rfl,map_div₀,map_pow,map_pow,he,div_self (pow_ne_zero _ ((w).ne_zero_iff.mpr hb))]
  let Z : A := ⟨z,hz.le⟩
  have hu : φ Z ≠ 0 := (localResidue_nonzero_iff_valuation_one v Z).mpr hz
  have hD : 4*φ Z+27 ≠ 0 := by
    intro e
    have hr : (3:k)^3 + φ Z * 3 + φ Z = 0 := by linear_combination e
    have hs : 3 * (3:k)^2 + φ Z ≠ 0 := by
      intro h'
      exact (mul_ne_zero (tameResidue_three_ne_zero v hv) hu) (by linear_combination e - h')
    obtain ⟨x,hx⟩ := kramer_cubic_lift v 1 Z Z 3 (by simpa using hr) (by simpa using hs)
    apply h (b/a*x)
    change 1*x^3+a^3/b^2*x+a^3/b^2 = 0 at hx
    field_simp at hx ⊢
    linear_combination b*hx
  have hh : w (4*z+27) = 1 := by
    have e : φ (4*Z+27) ≠ 0 := by simpa [map_ofNat] using hD
    have he' := (localResidue_nonzero_iff_valuation_one v (4*Z+27)).mp e
    change w ((A).subtype (4*Z+27)) = 1 at he'
    rw [map_add,map_mul,map_ofNat,map_ofNat] at he'
    exact he'
  rw [show 4*a^3+27*b^2 = (4*z+27)*b^2 by unfold z; field_simp,map_mul,hh,one_mul,map_pow]

end SelmerRank.HigherRecord

