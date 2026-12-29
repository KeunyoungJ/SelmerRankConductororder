import SelmerRank.InfiniteSelmerDecomposition
import Mathlib.LinearAlgebra.Quotient.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank
variable (p : ℕ) [Fact p.Prime]

def padicIntRange (p : ℕ) [Fact p.Prime] : Submodule ℤ_[p] ℚ_[p] where
  carrier := (padicIntegerMap p).range
  zero_mem' := AddSubgroup.zero_mem _
  add_mem' := AddSubgroup.add_mem _
  smul_mem' := by
    intro a x hx
    obtain ⟨y,rfl⟩ := hx
    exact ⟨a*y,by rfl⟩

instance padicDivisible_module : Module ℤ_[p] (PadicDivisible p) :=
  inferInstanceAs (Module ℤ_[p] (ℚ_[p] ⧸ padicIntRange p))

theorem padicDivisible_smul_mk (a : ℤ_[p]) (x : ℚ_[p]) :
    a • (QuotientAddGroup.mk' (padicIntegerMap p).range x) =
      QuotientAddGroup.mk' (padicIntegerMap p).range ((a:ℚ_[p])*x) := rfl

theorem padicGenerator_smul (a : ℕ) (z : ℤ_[p]) :
    z • padicGenerator p a = padicDivision p a z := by
  unfold padicGenerator padicDivision
  change z • (QuotientAddGroup.mk' (padicIntegerMap p).range (((1:ℤ_[p]):ℚ_[p])/(p:ℚ_[p])^a)) =
    QuotientAddGroup.mk' (padicIntegerMap p).range ((z:ℚ_[p])/(p:ℚ_[p])^a)
  rw [padicDivisible_smul_mk]
  congr 1
  simp [div_eq_mul_inv]

theorem padicGenerator_smul_eq_iff (a : ℕ) (z w : ℤ_[p]) :
    z • padicGenerator p a = w • padicGenerator p a ↔
      PadicInt.toZModPow (p:=p) a z = PadicInt.toZModPow (p:=p) a w := by
  rw [padicGenerator_smul,padicGenerator_smul]
  change (padicDivisionToTorsion p a z).val = (padicDivisionToTorsion p a w).val ↔ _
  rw [Subtype.val_inj,← sub_eq_zero,← map_sub,← AddMonoidHom.mem_ker,padicDivision_ker,AddMonoidHom.mem_ker]
  change PadicInt.toZModPow (p:=p) a (z-w) = 0 ↔ _
  rw [map_sub,sub_eq_zero]

theorem padicTorsionEquiv_division (a : ℕ) (z : ℤ_[p]) :
    padicTorsionEquiv p a (padicDivisionToTorsion p a z) = PadicInt.toZModPow (p:=p) a z := by
  unfold padicTorsionEquiv
  rw [AddEquiv.trans_apply,show (QuotientAddGroup.quotientKerEquivOfSurjective _ (padicDivision_surjective p a)).symm
      (padicDivisionToTorsion p a z) = QuotientAddGroup.mk z from by
        apply (QuotientAddGroup.quotientKerEquivOfSurjective _ (padicDivision_surjective p a)).injective
        rw [AddEquiv.apply_symm_apply]; rfl]
  rfl

theorem padicTorsionEquiv_generator (a n : ℕ) (x : killedSubgroup (PadicDivisible p) (p^a))
    (hx : x.val = n • padicGenerator p a) : padicTorsionEquiv p a x = (n:ZMod (p^a)) := by
  have he : x = padicDivisionToTorsion p a (n:ℤ_[p]) := by
    apply Subtype.ext
    exact hx.trans (padicDivision_natCast p a n).symm
  rw [he,padicTorsionEquiv_division,map_natCast]

end SelmerRank
