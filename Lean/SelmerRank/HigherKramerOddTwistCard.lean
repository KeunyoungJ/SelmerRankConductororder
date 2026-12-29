import SelmerRank.HigherKramerTwistCard
import SelmerRank.HigherKramerOddGoodDouble
import SelmerRank.HigherKramerTwistDimension

/-! At odd residue characteristic a short curve and its quadratic twist
have equal indices of doubling. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local instance kramerOddCardChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_division_card (h₂ : (2:LocalResidue v) ≠ 0) (x y : F) (d : Fˣ)
    (hd : (localShort x y).Δ ≠ 0) (ht : (localShortTwist x y d).Δ ≠ 0) :
    Nat.card (DivisionQuotient (localShort x y).toAffine.Point 2) =
      Nat.card (DivisionQuotient (localShortTwist x y d).toAffine.Point 2) := by
  let : (localShort x y).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hd)
  let : (localShortTwist x y d).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr ht)
  have h₀ : localNatOrder v 2 = 0 := by
    have h : localValuation v ((2:LocalIntegers v):F) = 1 :=
      (localResidue_nonzero_iff_valuation_one v 2).mp (by rw [map_ofNat]; exact h₂)
    simp [localNatOrder,h]
  rw [(mattuck_division_card v (mattuck_direct K) _ _ (by decide)).2,
    (mattuck_division_card v (mattuck_direct K) _ _ (by decide)).2,Nat.cast_ofNat,h₀,pow_zero,
    mul_one,mul_one]
  simp only [two_nsmul]
  rw [show localShort x y = ⟨0,0,0,x,y⟩ from rfl,
    show localShortTwist x y d = ⟨0,0,0,d.val^2*x,d.val^3*y⟩ from rfl,
    kramer_residue_card x y (by norm_num) hd,
    kramer_residue_card _ _ (by norm_num) ht]
  exact kramer_twist_roots x y d

theorem kramer_odd_twist_dimension (d : Kˣ) (hodd : ¬ (2:ℤ) ∣ ordPrime K v d)
    (p : A × A) (h₂' : (2:LocalResidue v) ≠ 0) (hg : w (localEquation v p).Δ = 1)
    (hd : (localEquation v p).Δ ≠ 0) (ht : (localTwistEquation v d p).Δ ≠ 0) :
    quadraticNormDimension (finiteUnitsMap v d) (odd_order_local_nonsquare v d hodd) (localEquation v p) =
      quadraticNormDimension (finiteUnitsMap v d) (odd_order_local_nonsquare v d hodd) (localTwistEquation v d p) := by
  let e := finiteUnitsMap v d
  let h : ∀ z : F, z^2 ≠ e.val := odd_order_local_nonsquare v d hodd
  let W := localShort (p.1:F) (p.2:F)
  let V := localShortTwist (p.1:F) (p.2:F) e
  let : W.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut e h
  have h₁ := kramer_odd_good_double v d hodd p h₂' hg
  have h₂ := kramer_twist_double e h (p.1:F) (p.2:F) σ hσ h₁
  apply (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective
  change 2 ^ quadraticNormDimension e h W = 2 ^ quadraticNormDimension e h V
  rw [←kramer_finite_card v e h W hd,←kramer_finite_card v e h V ht,
    kramer_double_card v e h W h₁,kramer_double_card v e h V h₂]
  exact kramer_odd_division_card v h₂' _ _ _ hd ht

end SelmerRank.HigherRecord


