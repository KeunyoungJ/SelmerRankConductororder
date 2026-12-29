import SelmerRank.DivisionCard
import Mathlib.NumberTheory.Padics.RingHoms

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank

variable (p : ℕ) [Fact p.Prime]

def padicIntegerMap : ℤ_[p] →+ ℚ_[p] :=
  {toFun := fun x => x, map_zero' := rfl,map_add' := fun _ _ => rfl}

abbrev PadicDivisible := ℚ_[p] ⧸ (padicIntegerMap p).range

def padicDivision (a : ℕ) : ℤ_[p] →+ PadicDivisible p :=
  (QuotientAddGroup.mk' _).comp
    {toFun := fun x => (x:ℚ_[p])/((p:ℚ_[p])^a),map_zero' := by simp,map_add' := fun x y => by rw [PadicInt.coe_add,add_div]}

theorem padicDivision_killed (a : ℕ) (x : ℤ_[p]) :
    p^a • padicDivision p a x = 0 := by
  change p^a • (QuotientAddGroup.mk' (padicIntegerMap p).range ((x:ℚ_[p])/(p:ℚ_[p])^a)) = _
  rw [← map_nsmul]
  have hp : (p:ℚ_[p])^a ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have he : p^a • ((x:ℚ_[p])/(p:ℚ_[p])^a) = (x:ℚ_[p]) := by
    rw [nsmul_eq_mul,Nat.cast_pow,← mul_div_assoc,mul_div_cancel_left₀ _ hp]
  rw [he]
  exact QuotientAddGroup.eq_zero_iff (x:ℚ_[p]) |>.mpr ⟨x,rfl⟩

def padicDivisionToTorsion (a : ℕ) : ℤ_[p] →+ killedSubgroup (PadicDivisible p) (p^a) :=
  (padicDivision p a).codRestrict _ (padicDivision_killed p a)

theorem padicDivision_surjective (a : ℕ) : Function.Surjective (padicDivisionToTorsion p a) := by
  intro x
  let y := x.val.out
  have hy : QuotientAddGroup.mk (s:=(padicIntegerMap p).range) y = x.val := Quotient.out_eq _
  have hx : p^a • x.val = 0 := x.property
  rw [← hy] at hx
  change p^a • (QuotientAddGroup.mk' (padicIntegerMap p).range y) = 0 at hx
  rw [← map_nsmul] at hx
  obtain ⟨z,hz⟩ := (QuotientAddGroup.eq_zero_iff (p^a • y)).mp hx
  refine ⟨z,Subtype.ext ?_⟩
  change (QuotientAddGroup.mk' (padicIntegerMap p).range ((z:ℚ_[p])/(p:ℚ_[p])^a)) = x.val
  have hp : (p:ℚ_[p])^a ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  change (z:ℚ_[p]) = p^a • y at hz
  rw [hz,nsmul_eq_mul,Nat.cast_pow,mul_div_cancel_left₀ _ hp]
  exact hy

theorem padicDivision_ker (a : ℕ) : (padicDivisionToTorsion p a).ker =
    (PadicInt.toZModPow (p:=p) a).toAddMonoidHom.ker := by
  ext x
  change (padicDivisionToTorsion p a x = 0) ↔ (PadicInt.toZModPow (p:=p) a x = 0)
  rw [← Subtype.val_inj]
  change (QuotientAddGroup.mk (s := (padicIntegerMap p).range) ((x:ℚ_[p])/(p:ℚ_[p])^a)) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff,← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  have hp : (p:ℚ_[p])^a ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    apply PadicInt.coe_inj.mp
    change (x:ℚ_[p]) = (p:ℚ_[p])^a*(z:ℚ_[p])
    change (z:ℚ_[p]) = (x:ℚ_[p])/(p:ℚ_[p])^a at hz
    rw [hz,← mul_div_assoc,mul_div_cancel_left₀ _ hp]
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    change (z:ℚ_[p]) = (x:ℚ_[p])/(p:ℚ_[p])^a
    rw [hz,PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast,mul_div_cancel_left₀ _ hp]

theorem padicResidue_surjective (a : ℕ) : Function.Surjective (PadicInt.toZModPow (p:=p) a) := by
  intro x
  refine ⟨(x.val : ℤ_[p]),?_⟩
  rw [map_natCast,ZMod.natCast_zmod_val]

def padicTorsionEquiv (a : ℕ) : killedSubgroup (PadicDivisible p) (p^a) ≃+ ZMod (p^a) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (padicDivision_surjective p a)).symm.trans
    ((QuotientAddGroup.congr (padicDivisionToTorsion p a).ker
      (PadicInt.toZModPow (p:=p) a).toAddMonoidHom.ker (AddEquiv.refl _) (by simp [padicDivision_ker])).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (PadicInt.toZModPow (p:=p) a).toAddMonoidHom (padicResidue_surjective p a)))

theorem padicTorsion_card (a : ℕ) : Nat.card (killedSubgroup (PadicDivisible p) (p^a)) = p^a := by
  let : NeZero (p^a) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [Nat.card_congr (padicTorsionEquiv p a).toEquiv,Nat.card_zmod]

end SelmerRank
