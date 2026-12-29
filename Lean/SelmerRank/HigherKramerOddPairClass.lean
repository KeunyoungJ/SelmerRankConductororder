import SelmerRank.HigherKramerOddHensel
import SelmerRank.HigherKramerRootResidual
import SelmerRank.HigherKramerRootDimension

/-! Even-order elements have one of the two unramified square classes at every odd prime. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

variable (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v

theorem kramer_odd_pair_class (h₂ : (2:LocalResidue v) ≠ 0)
    (a : Kˣ) (he : ordPrime K v a = 0)
    (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v a).val)
    (x : F) (hx : x ≠ 0) (ho : (2:ℤ) ∣ completionOrder v x) :
    (∃ y : F, y^2 = x) ∨ ∃ y : F, y ≠ 0 ∧ x = (finiteUnitsMap v a).val*y^2 := by
  by_cases hh : ∃ y : F, y^2 = x
  · exact Or.inl hh
  push Not at hh
  have hu : (2:ℤ) ∣ (w x).log := by unfold completionOrder at ho; omega
  obtain ⟨m,hm⟩ := hu
  let t := (finiteUnitsMap v (globalUniformizer v)) ^ (-m)
  let e := Units.mk0 x hx / t^2
  have ht : Units.mk0 x hx = t^2*e := by rw [show e = Units.mk0 x hx / t^2 from rfl,mul_div_cancel]
  have hu' : w e.val = 1 := by
    rw [show e = Units.mk0 x hx / t^2 from rfl,Units.val_div_eq_div_val,Units.val_mk0,
      Units.val_pow_eq_pow_val,map_div₀,map_pow,
      ←WithZero.exp_log ((w).ne_zero_iff.mpr hx),hm,
      hilbert_uniformizer_value,←WithZero.exp_nsmul,←WithZero.exp_sub,←WithZero.exp_zero,
      WithZero.exp_injective.eq_iff,nsmul_eq_mul]
    omega
  let z : A := ⟨e.val,hu'.le⟩
  have hz : (z:F) = e.val := rfl
  have hn : ¬ IsSquare (IsLocalRing.residue A z) := by
    intro hs
    obtain ⟨y,hy⟩ := kramer_odd_residue_lift v h₂ z ((localResidue_nonzero_iff_valuation_one v z).mpr hu') hs
    apply hh (t.val*y)
    have ht' := congrArg Units.val ht
    rw [mul_pow,hy,hz]
    exact ht'.symm
  have hu₀ : w (finiteUnitsMap v a).val = 1 := by
    change w (algebraMap K F a.val) = 1
    rw [localValuation_algebraMap_exp v a.ne_zero,coeffOrder_unit,he,neg_zero,WithZero.exp_zero]
  let D : A := ⟨(finiteUnitsMap v a).val,hu₀.le⟩
  have hD : ¬ IsSquare (IsLocalRing.residue A D) := by
    intro hs
    obtain ⟨y,hy⟩ := kramer_odd_residue_lift v h₂ D ((localResidue_nonzero_iff_valuation_one v D).mpr hu₀) hs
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
  obtain ⟨y,hy⟩ := kramer_odd_residue_lift v h₂ (z*D)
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


