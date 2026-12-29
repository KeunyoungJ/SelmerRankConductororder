import SelmerRank.HigherKramerLift
import SelmerRank.HigherKramerRootResidual

/-! Small perturbations of base units are squares over an
unramified quadratic extension at a tame prime. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A
local instance kramerExtensionChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

variable (a : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ a.val)
local notation "L" => QuadraticField a h
local notation "i" => algebraMap F L
variable (B : ValuationSubring (QuadraticField a h))
    (hB : B.comap (algebraMap (LocalField v) (QuadraticField a h)) = LocalIntegers v)
local notation "g" => kramerResidueMap v a h B hB
local notation "f" => kramerIntegralMap v a h B hB
local notation "ψ" => IsLocalRing.residue B
local notation "T" => IsLocalRing.ResidueField B

include hB in
theorem kramer_extension_unit (x : F) (hx : w x ≤ 1) :
    (B.valuation (i x) = 1 ↔ w x = 1) ∧ (B.valuation (i x) < 1 ↔ w x < 1) := by
  let z : A := ⟨x,hx⟩
  have h₁ : B.valuation (i x) = 1 ↔ w x = 1 := by
    change B.valuation (f z) = 1 ↔ w (z:F) = 1
    rw [←B.valuation_eq_one_iff,←localResidue_nonzero_iff_valuation_one,
      ←IsLocalRing.residue_ne_zero_iff_isUnit]
    change g (φ z) ≠ 0 ↔ φ z ≠ 0
    exact map_ne_zero_iff _ (g).injective
  have h₂ : B.valuation (i x) ≤ 1 := (B.valuation_le_one_iff _).mpr (f z).property
  exact ⟨h₁,by rw [lt_iff_le_and_ne,lt_iff_le_and_ne, and_iff_right h₂,and_iff_right hx,ne_eq,ne_eq,h₁]⟩

include hB in
theorem kramer_extension_close (hv : (6:𝓞 K) ∉ v.asIdeal) (ha : w a.val = 1)
    (x : L) (hx : B.valuation (x-1) < 1) : ∃ y : L, y^2 = x := by
  let u : A := ⟨a.val,ha.le⟩
  have hn : ¬IsSquare (φ u) := by
    intro hs
    obtain ⟨y,hy⟩ := local_residue_square_lift v hv u
      ((localResidue_nonzero_iff_valuation_one v u).mpr ha) hs
    exact h y hy
  let z : B := ⟨x,by
    rw [←B.valuation_le_one_iff]
    have hu := ((B.valuation).map_add (x-1) 1).trans (max_le hx.le (map_one _).le)
    rwa [sub_add_cancel] at hu⟩
  have hz : ψ z = 1 := by
    rw [←map_one ψ,←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff]
    exact (B.valuation_lt_one_iff _).mpr (by rw [←ValuationSubring.coe_subtype,map_sub,map_one]; exact hx)
  have h₂ : (2:T) ≠ 0 := by
    rw [←map_ofNat g 2]
    exact (map_ne_zero g).mpr (tameResidue_two_ne_zero v hv)
  obtain ⟨y,_,hy⟩ := kramer_lift_simple v a h B hB u rfl hn 0 1 0 z 1 (by simp [hz])
    (by simpa using h₂)
  exact ⟨y,by simpa using congrArg B.subtype hy⟩

end SelmerRank.HigherRecord

