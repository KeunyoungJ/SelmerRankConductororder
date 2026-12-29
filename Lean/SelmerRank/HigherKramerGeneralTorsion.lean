import SelmerRank.HigherKramerGeneralTriple
import SelmerRank.GoodRamifiedNorm

/-! The residue two-torsion has odd binary dimension precisely
when the general equation's discriminant is a nonsquare. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k : Type} [Field k] (j a b : k)
local notation "W" => (WeierstrassCurve.mk 0 j 0 a b : WeierstrassCurve k)
local notation "S" => {r : k // r^3 + j*r^2 + a*r + b = 0}

theorem kramer_general_residue_card (h₂ : (2:k) ≠ 0) (hd : (W).Δ ≠ 0) :
    Nat.card {P : (W).toAffine.Point // P+P = 0} = Nat.card (Option S) := by
  have hroot (r : S) : (W).toAffine.Nonsingular r.val 0 := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp
    rw [Affine.equation_iff]
    simp
    exact r.property.symm
  let f : Option S → {P : (W).toAffine.Point // P+P = 0} := fun r => match r with
    | none => ⟨0,by simp⟩
    | some x => ⟨Affine.Point.some x.val 0 (hroot x),
        Affine.Point.add_self_of_Y_eq (by simp [Affine.negY])⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro x y h
    cases x <;> cases y
    · rfl
    · exact False.elim (Affine.Point.some_ne_zero _ ((congrArg Subtype.val h).symm))
    · exact False.elim (Affine.Point.some_ne_zero _ (congrArg Subtype.val h))
    · exact congrArg some (Subtype.ext (Affine.Point.some.inj (congrArg Subtype.val h)).1)
  · rintro ⟨P,hP⟩
    cases P with
    | zero => exact ⟨none,rfl⟩
    | some x y hxy =>
      have hy : y = 0 := by
        have he : y = (W).toAffine.negY x y := by
          by_contra hne
          rw [Affine.Point.add_self_of_Y_ne hne] at hP
          exact Affine.Point.some_ne_zero _ hP
        simp [Affine.negY] at he
        exact (mul_eq_zero.mp (show (2:k)*y = 0 by linear_combination he)).resolve_left h₂
      subst y
      have he := hxy.1
      rw [Affine.equation_iff] at he
      simp at he
      exact ⟨some ⟨x,he.symm⟩,Subtype.ext rfl⟩

theorem kramer_general_residue_parity [Fintype k] (h₂ : (2:k) ≠ 0) (hd : (W).Δ ≠ 0) :
    (Nat.log 2 (Nat.card {P : (W).toAffine.Point // P+P = 0}) : ZMod 2) =
      if IsSquare (W).Δ then 0 else 1 := by
  have he : (W).Δ = 4^2 * ((Cubic.mk 1 j a b).discr) := by
    simp [Cubic.discr,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  rw [he] at hd
  have hh := kramer_general_cubic_roots h₂ j a b (mul_ne_zero_iff.mp hd).2
  have h₄ : (4:k) ≠ 0 := by rw [show (4:k) = 2^2 by ring]; exact pow_ne_zero _ h₂
  have hsq : IsSquare (W).Δ ↔ IsSquare ((Cubic.mk 1 j a b).discr) := by
    rw [he]
    constructor
    · rintro ⟨r,hr⟩
      refine ⟨r/4,?_⟩
      field_simp
      linear_combination hr
    · exact fun h => (IsSquare.sq _).mul h
  rw [kramer_general_residue_card j a b h₂ (he.symm ▸ hd),Nat.card_eq_fintype_card,Fintype.card_option,
    ←Nat.card_eq_fintype_card]
  simp only [hsq]
  rcases hh with ⟨h,h'|h'⟩|⟨h,h'⟩ <;> rw [h'] <;> simp only [h,ite_true,ite_false] <;> decide

end SelmerRank.HigherRecord
