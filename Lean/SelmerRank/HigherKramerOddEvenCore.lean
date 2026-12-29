import SelmerRank.HigherKramerOddEvenTangent
import SelmerRank.HigherKramerOddEvenSplit
import SelmerRank.HigherKramerOddEvenScale
import SelmerRank.HigherKramerOddEvenGood
import SelmerRank.HigherKramerOddEvenPotential
import SelmerRank.HigherKramerOddEvenBad

/-! The parity of the norm index at three for a rational root with a dominant derivative and even pair order. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddEvenCoreChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_even_core (hC : LocalConductorInput K) (hv : residueCharacteristic v = 3)
    (h₂ : (2:LocalResidue v) ≠ 0) (a : Kˣ) (he : ordPrime K v a = 0)
    (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v a).val)
    (p : LocalIntegers v × LocalIntegers v) (hd : (localEquation v p).Δ ≠ 0)
    (hf : localConductorExponent v hC (localEquation v p) = 1 ∨
      localConductorExponent v hC (localEquation v p) = 2)
    (r : F) (hr : r^3+(p.1:F)*r+(p.2:F) = 0)
    (ho : (2:ℤ) ∣ completionOrder v (-3*r^2-4*(p.1:F)))
    (hc : w (-3*r^2-4*(p.1:F)) ≤ w (3*r^2+(p.1:F))) :
    (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
      (localConductorExponent v hC (localEquation v p) : ZMod 2) := by
  let W := localEquation v p
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  let : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hd⟩
  let C := 3*r^2+W.a₄
  let D := -3*r^2-4*W.a₄
  have hD : D ≠ 0 := by
    intro e
    apply hd
    rw [localEquation_disc,localDiscriminant]
    change -(16:F)*(4*(p.1:F)^3+27*(p.2:F)^2) = _
    rw [show (p.2:F) = -(r^3+(p.1:F)*r) by linear_combination hr]
    change -3*r^2-4*(p.1:F) = 0 at e
    linear_combination 16*(3*r^2+(p.1:F))^2*e
  have hr' : shortRhs W r = 0 := hr
  have hu : w C = max (w (3*r)^2) (w D) := by
    have hs : w (4*C) = w C := by rw [map_mul,kramer_odd_v4 v h₂,one_mul]
    apply le_antisymm
    · rw [←hs,show 4*C = (3*r)^2-D by unfold D C; ring]
      exact ((w).map_sub _ _).trans (by rw [map_pow])
    apply max_le _ hc
    change w (3*r)^2 ≤ w C
    rw [←hs,←map_pow,show (3*r)^2 = D+4*C by unfold D C; ring]
    exact ((w).map_add _ _).trans (max_le (hc.trans_eq hs.symm) le_rfl)
  have h₁ : ¬ (4:ℤ) ∣ completionOrder v C →
      (quadraticNormDimension (finiteUnitsMap v a) h W : ZMod 2) = 0 := by
    intro hh
    rcases kramer_odd_pair_class v h₂ a he h D hD ho with ⟨t,ht⟩|⟨t,ht,ht'⟩
    · rw [kramer_odd_even_split v h₂ a he h W hd r hr' t ht hu hh]
      decide
    rw [kramer_odd_even_tangent v h₂ _ h W r hr' t ht ht' hu ho hh]
    rfl
  change (quadraticNormDimension (finiteUnitsMap v a) h W : ZMod 2) = _
  rcases lt_or_ge (w D) (w (3*r)^2) with hclose|hclose
  · rw [kramer_odd_even_potential v hC hv p hd r hr hclose]
    by_cases hm : (2:ℤ) ∣ completionOrder v (3*r)
    · rw [kramer_odd_even_scale v h₂ a he h W r hr' hm hclose ho,
        show (completionOrder v (3*r):ZMod 2) = 0 from (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hm]
      rfl
    rw [h₁ (by
      intro hn
      unfold completionOrder at hn
      rw [hu,max_eq_left hclose.le,WithZero.log_pow,nsmul_eq_mul] at hn
      unfold completionOrder at hm
      omega)]
    have h₀ : (completionOrder v (3*r):ZMod 2) ≠ 0 :=
      fun e => hm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
    exact (show ∀ y : ZMod 2, y ≠ 0 → 0 = 1+y by decide) _ h₀
  have hC' : w C = w D := hu.trans (max_eq_right hclose)
  rw [kramer_odd_even_bad v hC hv p hd hf r hr hclose hC']
  rw [h₁ (by
    intro h₄
    unfold completionOrder at h₄
    rw [hC'] at h₄
    have hf' := kramer_odd_even_good v hC W hd r hr' h₂ hclose hC' h₄
    change localConductorExponent v hC (localEquation v p) = 0 at hf'
    omega)]
  decide

end SelmerRank.HigherRecord
