import SelmerRank.HigherKramerOddUnits
import SelmerRank.HigherKramerOddTrace
import SelmerRank.HigherKramerUnramifiedNorm

/-! At any odd residue characteristic a nonsplit unit parameter
satisfies the local norm formula on a short curve of good reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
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
local instance kramerOddUnramifiedChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_good_norm_zero (h₂' : (2:k) ≠ 0) (d : Fˣ)
    (h : ∀ x : F, x^2 ≠ d.val) (a : A) (ha : (a:F) = d.val) (hn : ¬ IsSquare (φ a))
    (p : A × A) (hg : w (localEquation v p).Δ = 1) :
    quadraticNormDimension d h (localEquation v p) = 0 := by
  let W : WeierstrassCurve A := ⟨0,0,0,p.1,p.2⟩
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  let : W.IsElliptic := good_short_model v p hg
  obtain ⟨B,hB⟩ := exists_valuationSubring_extension (L:=QuadraticField d h) A
  exact kramer_norm_zero v d h _ (kramer_odd_norm_surjective v d h B hB W h₂' a ha hn)

variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
theorem kramer_odd_good_unramified (h₂' : (2:k) ≠ 0) (d : Fˣ)
    (h : ∀ x : F, x^2 ≠ d.val) (a : A) (ha : (a:F) = d.val) (hn : ¬ IsSquare (φ a))
    (p : A × A) (hg : w (localEquation v p).Δ = 1) (hd : (localShort (p.1:F) (p.2:F)).Δ ≠ 0) :
    (quadraticNormDimension d h (localShort (p.1:F) (p.2:F)) : ZMod 2) =
      R.bit v (localShortTwist (p.1:F) (p.2:F) d) + R.bit v (localShort (p.1:F) (p.2:F)) +
        normBit d (-1 * Units.mk0 _ hd) := by
  have hu : w d.val = 1 := by
    rw [←ha]
    exact (localResidue_nonzero_iff_valuation_one v a).mp (fun he => hn ⟨0,by rw [he,zero_mul]⟩)
  have h₁ := kramer_odd_good_norm_zero v h₂' d h a ha hn p hg
  have h₂ := kramer_unit_root v R _ (localEquation_integral v p) hg
  have h₃ := kramer_unit_twist v R d hu p hg
  have h₄ : normBit d (-1 * Units.mk0 _ hd) = 0 := by
    apply (normBit_eq_zero _ _).mpr
    apply kramer_odd_unit_norm v h₂' d _ hu
    rw [Units.val_mul,Units.val_neg,Units.val_one,Units.val_mk0,neg_mul,one_mul,(w).map_neg]
    exact hg
  rw [h₃,h₄]
  change (quadraticNormDimension d h (localEquation v p):ZMod 2) = 0 + R.bit v (localEquation v p) + 0
  rw [h₂,h₁]
  simp

end SelmerRank.HigherRecord


