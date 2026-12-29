import SelmerRank.HigherKramerExtensionUnit
import SelmerRank.HigherKramerOddHensel
import SelmerRank.HigherKramerRootResidual

/-! Small perturbations of base units are squares over an
unramified quadratic extension at an odd prime. -/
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
local instance kramerOddExtensionChar (v : FinitePrime K) : CharZero (LocalField v) :=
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
theorem kramer_odd_extension_close (hv : (2:LocalResidue v) ≠ 0) (ha : w a.val = 1)
    (x : L) (hx : B.valuation (x-1) < 1) : ∃ y : L, y^2 = x := by
  let u : A := ⟨a.val,ha.le⟩
  have hn : ¬IsSquare (φ u) := by
    intro hs
    obtain ⟨y,hy⟩ := kramer_odd_residue_lift v hv u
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
    exact (map_ne_zero g).mpr (hv)
  obtain ⟨y,_,hy⟩ := kramer_lift_simple v a h B hB u rfl hn 0 1 0 z 1 (by simp [hz])
    (by simpa using h₂)
  exact ⟨y,by simpa using congrArg B.subtype hy⟩

end SelmerRank.HigherRecord
