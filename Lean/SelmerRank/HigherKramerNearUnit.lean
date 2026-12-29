import SelmerRank.HigherKramerPerturb
import SelmerRank.HigherHilbertOdd

/-! Unit square classes and a nonsquare unit obtained by subtracting
a square from a second square. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerNearUnitChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_near_unit (hv : (6:𝓞 K) ∉ v.asIdeal)
    (x y : F) (hx : w x = 1) (hy : w y < 1) :
    w (x+y) = 1 ∧ ∃ u : F, u ≠ 0 ∧ x+y = x*u^2 := by
  have h₁ : w (x+y) = 1 := by rw [(w).map_add_eq_of_lt_left (hy.trans_eq hx.symm),hx]
  have hn : x ≠ 0 := (w).ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  obtain ⟨u,hu⟩ := kramer_square_perturb v hv 1 (-(y/x)) (by
    rw [(w).map_neg,map_div₀,hx,div_one,map_one,one_pow]; exact hy)
  have he : x+y = x*u^2 := by
    rw [hu]
    field_simp
    ring
  exact ⟨h₁,u,fun e => (w).ne_zero_iff.mp (h₁.trans_ne one_ne_zero)
    (by rw [he,e]; simp),he⟩

theorem kramer_nonsquare_difference (hv : (6:𝓞 K) ∉ v.asIdeal)
    (b : F) (hb : w b = 1) (s : F) (hs : s^2 = b) :
    ∃ z : F, w (z^2-b) = 1 ∧ ∀ y : F, y^2 ≠ z^2-b := by
  obtain ⟨u,hu,hn⟩ := hilbert_nonsquare_unit v hv
  have h₁ : ∀ z : F, z^2 ≠ u.val := by
    intro z hz
    have hz' : w z ≤ 1 := by
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le
      rw [←map_pow,hz,hu,one_pow]
    let Z : LocalIntegers v := ⟨z,hz'⟩
    apply hn
    exact ⟨IsLocalRing.residue _ Z,by rw [←map_mul,←pow_two]; exact congrArg _ (Subtype.ext hz.symm)⟩
  have h₂ : w (1-u.val) = 1 := by
    refine le_antisymm (((w).map_sub _ _).trans (by rw [map_one,hu,max_self])) (le_of_not_gt ?_)
    intro h
    obtain ⟨z,hz⟩ := kramer_square_perturb v hv 1 (1-u.val) (by rw [map_one,one_pow]; exact h)
    exact h₁ z (by rw [hz,one_pow,sub_sub_cancel])
  have h₃ : 1-u.val ≠ 0 := (w).ne_zero_iff.mp (h₂.trans_ne one_ne_zero)
  let z := s*(1+u.val)/(1-u.val)
  have he : z^2-b = (2*s/(1-u.val))^2*u.val := by
    rw [←hs]
    unfold z
    field_simp
    ring
  refine ⟨z,?_,?_⟩
  · rw [he,map_mul,map_pow,map_div₀,map_mul,(localTame_constants v hv).1,h₂,div_one,one_mul,
      ←map_pow,hs,hb,hu,one_mul]
  intro y hy
  have hs₀ : s ≠ 0 := fun e => (w).ne_zero_iff.mp (hb.trans_ne one_ne_zero) (by rw [←hs,e]; simp)
  apply h₁ (y/(2*s/(1-u.val)))
  rw [div_pow,hy,he,mul_div_cancel_left₀ _ (pow_ne_zero _
    (div_ne_zero (mul_ne_zero (by norm_num) hs₀) h₃))]

end SelmerRank.HigherRecord

