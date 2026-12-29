import SelmerRank.PadicScalarModule

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank
variable (p : ℕ) [Fact p.Prime]

def padicEndTorsion (a : ℕ) (h : AddMonoid.End (PadicDivisible p)) :
    killedSubgroup (PadicDivisible p) (p^a) :=
  ⟨h (padicGenerator p a),by
    change p^a • h (padicGenerator p a) = 0
    rw [← map_nsmul,padicGenerator_nsmul_zero_iff p a (p^a) |>.mpr dvd_rfl,map_zero]⟩

def padicEndResidueValue (a : ℕ) (h : AddMonoid.End (PadicDivisible p)) : ZMod (p^a) :=
  padicTorsionEquiv p a (padicEndTorsion p a h)

theorem padicEndResidue_repr (a : ℕ) (h : AddMonoid.End (PadicDivisible p)) :
    h (padicGenerator p a) = (padicEndResidueValue p a h).val • padicGenerator p a := by
  let n := (padicEndResidueValue p a h).val
  have he : padicTorsionEquiv p a (padicDivisionToTorsion p a (n:ℤ_[p])) =
      padicTorsionEquiv p a (padicEndTorsion p a h) := by
    rw [padicTorsionEquiv_division,map_natCast]
    exact ZMod.natCast_zmod_val _
  have h' := congrArg Subtype.val ((padicTorsionEquiv p a).injective he)
  change padicDivision p a (n:ℤ_[p]) = h (padicGenerator p a) at h'
  rw [padicDivision_natCast] at h'
  exact h'.symm

def padicEndResidue (a : ℕ) : AddMonoid.End (PadicDivisible p) →+* ZMod (p^a) where
  toFun := padicEndResidueValue p a
  map_zero' := by unfold padicEndResidueValue padicEndTorsion; exact map_zero _
  map_one' := by
    unfold padicEndResidueValue
    simpa using padicTorsionEquiv_generator p a 1 (padicEndTorsion p a 1) (by simp [padicEndTorsion])
  map_add' f g := by
    unfold padicEndResidueValue
    rw [show padicEndTorsion p a (f+g) = padicEndTorsion p a f+padicEndTorsion p a g from rfl,map_add]
  map_mul' f g := by
    let n := (padicEndResidueValue p a f).val
    let m := (padicEndResidueValue p a g).val
    have he : (padicEndTorsion p a (f*g)).val = (n*m) • padicGenerator p a := by
      change f (g (padicGenerator p a)) = _
      rw [padicEndResidue_repr p a g,map_nsmul,padicEndResidue_repr p a f,mul_nsmul]
    change padicTorsionEquiv p a (padicEndTorsion p a (f*g)) = _
    rw [padicTorsionEquiv_generator p a (n*m) _ he,Nat.cast_mul]
    simp only [n,m,ZMod.natCast_zmod_val]

theorem padicEndResidue_compatible (a b : ℕ) (hab : a ≤ b) :
    (ZMod.castHom (pow_dvd_pow p hab) _).comp (padicEndResidue p b) = padicEndResidue p a := by
  ext h
  let n := (padicEndResidueValue p b h).val
  have hd : p^(b-a) • padicGenerator p b = padicGenerator p a := by
    have h' := padicGenerator_down p a (b-a)
    rwa [show a+(b-a)=b by omega] at h'
  have he : h (padicGenerator p a) = n • padicGenerator p a := by
    calc
      _ = h (p^(b-a) • padicGenerator p b) := by rw [hd]
      _ = p^(b-a) • (n • padicGenerator p b) := by rw [map_nsmul,padicEndResidue_repr p b h]
      _ = n • (p^(b-a) • padicGenerator p b) := by rw [← mul_nsmul,← mul_nsmul,mul_comm]
      _ = _ := by rw [hd]
  have hh := padicTorsionEquiv_generator p a n (padicEndTorsion p a h) he
  change (ZMod.castHom (pow_dvd_pow p hab) _) (padicEndResidueValue p b h) = padicEndResidueValue p a h
  change _ = padicTorsionEquiv p a (padicEndTorsion p a h)
  rw [hh,← show (n:ZMod (p^b)) = padicEndResidueValue p b h from ZMod.natCast_zmod_val _,map_natCast]

def padicEndToInteger : AddMonoid.End (PadicDivisible p) →+* ℤ_[p] :=
  PadicInt.lift (padicEndResidue_compatible p)

theorem padicEndToInteger_residue (a : ℕ) (h : AddMonoid.End (PadicDivisible p)) :
    PadicInt.toZModPow (p:=p) a (padicEndToInteger p h) = padicEndResidueValue p a h :=
  DFunLike.congr_fun (PadicInt.lift_spec (padicEndResidue_compatible p) a) h

theorem padicEndToInteger_smul (h : AddMonoid.End (PadicDivisible p)) (x : PadicDivisible p) :
    padicEndToInteger p h • x = h x := by
  obtain ⟨a,n,ha⟩ := padicDivisible_repr p x
  rw [← ha,map_nsmul,smul_comm (padicEndToInteger p h) n]
  congr 1
  rw [padicEndResidue_repr p a h]
  let m := (padicEndResidueValue p a h).val
  change padicEndToInteger p h • padicGenerator p a = m • padicGenerator p a
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p]]
  apply (padicGenerator_smul_eq_iff p a _ _).mpr
  rw [padicEndToInteger_residue,map_natCast]
  exact (ZMod.natCast_zmod_val _).symm

def padicScalarEnd : ℤ_[p] →ₗ[ℤ_[p]] AddMonoid.End (PadicDivisible p) where
  toFun z :=
    {toFun := fun x => z • x
     map_zero' := smul_zero _
     map_add' := smul_add _}
  map_add' z w := by ext x; exact add_smul z w x
  map_smul' z w := by ext x; exact mul_smul z w x

theorem padicScalarEnd_bijective : Function.Bijective (padicScalarEnd p) := by
  constructor
  · intro z w he
    apply PadicInt.ext_of_toZModPow.mp
    intro a
    apply (padicGenerator_smul_eq_iff p a z w).mp
    exact DFunLike.congr_fun he (padicGenerator p a)
  · intro h
    refine ⟨padicEndToInteger p h,?_⟩
    ext x
    exact padicEndToInteger_smul p h x

def padicScalarEndEquiv : ℤ_[p] ≃ₗ[ℤ_[p]] AddMonoid.End (PadicDivisible p) :=
  LinearEquiv.ofBijective _ (padicScalarEnd_bijective p)

end SelmerRank
