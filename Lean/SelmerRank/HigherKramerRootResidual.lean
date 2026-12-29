import SelmerRank.HigherKramerRootOrder
import SelmerRank.HigherKramerAdditiveSplit
import SelmerRank.HigherKramerRootDimension

/-! The unramified norm parity obligation at tame places is
reduced to multiplicative reduction and the ramified root pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

def TameRootResidual (hC : LocalConductorInput K) : Prop :=
  ∀ (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) (a : Kˣ),
    letI : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (h : ∀ z : LocalField v, z^2 ≠ (finiteUnitsMap v a).val),
      (localEquation v p).Δ ≠ 0 → localPrimitive v p →
      ordPrime K v a = 0 → 5 ≤ residueCharacteristic v →
      localConductorExponent v hC (localEquation v p) ≠ 0 →
      ∀ r : LocalField v, r^3+(p.1:LocalField v)*r+(p.2:LocalField v) = 0 →
      (localValuation v (p.1:LocalField v) = 1 ∨
        ¬ (2:ℤ) ∣ completionOrder v (-3*r^2-4*(p.1:LocalField v))) →
      (quadraticNormDimension (finiteUnitsMap v a) h (localEquation v p) : ZMod 2) =
        (localConductorExponent v hC (localEquation v p) : ZMod 2) +
          (completionOrder v (localEquation v p).Δ : ZMod 2)

variable (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v

theorem kramer_additive_small (p : A × A) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (hf : localForm v p ∈ localResidueIdeal v 1) (ha : w (p.1:F) < 1) :
    w (p.2:F) < 1 := by
  have hA : p.1 ∈ localResidueIdeal v 1 := by
    rw [localResidueIdeal_one]
    exact (Valuation.mem_maximalIdeal_iff (v:=w)).mpr ha
  have hz : localForm v p - 4*p.1^3 ∈ localResidueIdeal v 1 :=
    (localResidueIdeal v 1).sub_mem hf ((localResidueIdeal v 1).mul_mem_left _
      ((localResidueIdeal v 1).pow_mem_of_mem hA 3 (by decide)))
  rw [localForm,add_sub_cancel_left,localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,
    map_mul,map_pow,map_ofNat] at hz
  have h₂₇ : (27:LocalResidue v) ≠ 0 := by
    rw [show (27:LocalResidue v) = 3^3 by ring]
    exact pow_ne_zero _ (tameResidue_three_ne_zero v hv)
  have h₂ := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left h₂₇)
  exact lt_of_le_of_ne p.2.property (fun hz' => (localResidue_nonzero_iff_valuation_one v _).mpr hz' h₂)

theorem kramer_pair_square_class (hv : (6:𝓞 K) ∉ v.asIdeal)
    (a : Kˣ) (he : ordPrime K v a = 0)
    (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v a).val)
    (x : F) (hx : x ≠ 0) (ho : (2:ℤ) ∣ completionOrder v x) :
    (∃ y : F, y^2 = x) ∨ ∃ y : F, y ≠ 0 ∧ x = (finiteUnitsMap v a).val*y^2 := by
  by_cases hh : ∃ y : F, y^2 = x
  · exact Or.inl hh
  push Not at hh
  have hu : (2:ℤ) ∣ (w x).log := by unfold completionOrder at ho; omega
  obtain ⟨t,e,ht,hu',_,z,hz,hn⟩ := kramer_unit_parameter v hv (Units.mk0 x hx) hh hu
  have hu₀ : w (finiteUnitsMap v a).val = 1 := by
    change w (algebraMap K F a.val) = 1
    rw [localValuation_algebraMap_exp v a.ne_zero,coeffOrder_unit,he,neg_zero,WithZero.exp_zero]
  let D : A := ⟨(finiteUnitsMap v a).val,hu₀.le⟩
  have hD : ¬ IsSquare (IsLocalRing.residue A D) := by
    intro hs
    obtain ⟨y,hy⟩ := local_residue_square_lift v hv D ((localResidue_nonzero_iff_valuation_one v D).mpr hu₀) hs
    exact h y hy
  have hZ : IsLocalRing.residue A z ≠ 0 :=
    (localResidue_nonzero_iff_valuation_one v _).mpr (hz.symm ▸ hu')
  have hD' := (localResidue_nonzero_iff_valuation_one v D).mpr hu₀
  let : Fintype (LocalResidue v) := Fintype.ofFinite _
  have hp : IsSquare (IsLocalRing.residue A (z*D)) := by
    rw [map_mul]
    rcases hilbert_residue_square_pair _ _ hZ hD' with hu|hu|hu
    · exact (hn hu).elim
    · exact (hD hu).elim
    · exact hu
  obtain ⟨y,hy⟩ := local_residue_square_lift v hv (z*D)
    (by rw [map_mul]; exact mul_ne_zero hZ hD') hp
  have hy' : y^2 = e.val * (finiteUnitsMap v a).val := by
    rw [hy]
    exact congrArg (· * (finiteUnitsMap v a).val) hz
  have he' : x = (finiteUnitsMap v a).val * (t.val*y/(finiteUnitsMap v a).val)^2 := by
    rw [div_pow,mul_pow,hy']
    have hh' := congrArg Units.val ht
    rw [Units.val_mul,Units.val_pow_eq_pow_val] at hh'
    change x = t.val ^ 2 * e.val at hh'
    rw [hh']
    field_simp
  exact Or.inr ⟨_,fun hy₀ => hx (by rw [he',hy₀]; simp),he'⟩

end SelmerRank.HigherRecord

