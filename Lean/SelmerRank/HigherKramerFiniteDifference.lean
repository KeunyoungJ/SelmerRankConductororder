import SelmerRank.HigherKramerNearUnit

/-! A fixed nonzero translate of the squares of a finite field
of odd characteristic contains a nonsquare. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

theorem kramer_finite_difference {k : Type} [Field k] [Fintype k]
    (h₂ : (2:k) ≠ 0) (c : k) (hc : c ≠ 0) :
    ∃ x : k, ¬IsSquare (x^2+c) := by
  by_contra! e
  choose y hy using fun x => (isSquare_iff_exists_sq _).mp (e x)
  let f : k → k := fun x => y x - x
  have hu (x : k) : f x * (y x+x) = c := by
    unfold f
    linear_combination -hy x
  have hn (x : k) : f x ≠ 0 := fun he => hc (by rw [←hu x,he,zero_mul])
  have hi : Function.Injective f := by
    intro x z hx
    have hp := hu x
    rw [hx] at hp
    have hp' : y x+x = y z+z := mul_left_cancel₀ (hn z) (hp.trans (hu z).symm)
    change y x-x = y z-z at hx
    apply mul_left_cancel₀ h₂
    linear_combination hp' - hx
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hi 0
  exact hn x hx

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local notation "A" => LocalIntegers v
local notation "φ" => IsLocalRing.residue A

theorem kramer_unit_difference (hv : (6:𝓞 K) ∉ v.asIdeal) :
    ∃ x : F, w x ≤ 1 ∧ x ≠ 0 ∧ w (x^2+1) = 1 ∧ ∀ y : F, y^2 ≠ x^2+1 := by
  let : Fintype (LocalResidue v) := Fintype.ofFinite _
  obtain ⟨z,hz⟩ := kramer_finite_difference (tameResidue_two_ne_zero v hv) 1 one_ne_zero
  obtain ⟨u,hu⟩ := IsLocalRing.residue_surjective (R:=A) z
  have h₁ : (u:F) ≠ 0 := by
    intro e
    have e' : u = 0 := Subtype.ext e
    apply hz
    rw [←hu,e',map_zero,zero_pow (by decide),zero_add]
    exact ⟨1,by simp⟩
  have h₂ : ¬ IsSquare (φ (u^2+1)) := by rw [map_add,map_pow,map_one,hu]; exact hz
  have h₃ := (localResidue_nonzero_iff_valuation_one v (u^2+1)).mp
    (fun e => h₂ ⟨0,by rw [e,mul_zero]⟩)
  rw [←ValuationSubring.coe_subtype,map_add,map_pow,map_one] at h₃
  change w ((u:F)^2+1) = 1 at h₃
  refine ⟨u,u.property,h₁,h₃,?_⟩
  intro y hy
  have hy' : w y ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le
    rw [←map_pow,hy,h₃,one_pow]
  let Y : A := ⟨y,hy'⟩
  apply h₂
  refine ⟨φ Y,?_⟩
  rw [←map_mul,←pow_two]
  exact congrArg φ (Subtype.ext hy.symm)

end SelmerRank.HigherRecord

