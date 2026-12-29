import SelmerRank.StollVariableChange
import SelmerRank.LocalSwan

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K]

/-- Stoll's checked group isomorphism removes the earlier rank-only input. -/
theorem pointChangeInput_of_stoll [NumberField K] : PointChangeInput K := by
  intro W h C
  let := h
  exact ⟨Affine.Point.equivVariableChange W C⟩

theorem classRank_of_stoll [NumberField K] (p : Pair K) :
    classRank K (Quotient.mk (scale K 2) p) = Module.finrank ℤ (shortCurve p).toAffine.Point :=
  classRank_mk K pointChangeInput_of_stoll p

variable (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K)

/-- The coordinate-change isomorphism after any field extension. -/
def pointChangeOver (L : Type) [Field L] [Algebra K L] [DecidableEq L] :
    ((C • W)⁄L).toAffine.Point ≃+ (W⁄L).toAffine.Point := by
  letI : (W⁄L).IsElliptic := (isElliptic_iff _).mpr (by
    change IsUnit ((W.map (algebraMap K L)).Δ)
    rw [map_Δ]
    exact ((isElliptic_iff W).mp inferInstance).map _)
  exact (Affine.Point.equivOfEq (map_variableChange W C (algebraMap K L)).symm).trans
    (Affine.Point.equivVariableChange (W⁄L) (C.map (algebraMap K L)))

theorem pointChangeOver_zero {L : Type} [Field L] [Algebra K L] [DecidableEq L] :
    pointChangeOver W C L 0 = 0 := map_zero _

theorem pointChangeOver_some {L : Type} [Field L] [Algebra K L] [DecidableEq L]
    {x y : L} (h : (((C • W)⁄L).toAffine).Nonsingular x y) :
    ∃ h' : ((W⁄L).toAffine).Nonsingular
      ((algebraMap K L (C.u:K))^2*x+algebraMap K L C.r)
      ((algebraMap K L (C.u:K))^3*y+(algebraMap K L (C.u:K))^2*algebraMap K L C.s*x+algebraMap K L C.t),
      pointChangeOver W C L (.some x y h) = .some _ _ h' := by
  unfold pointChangeOver
  erw [AddEquiv.trans_apply,Affine.Point.equivOfEq_some,Affine.Point.equivVariableChange_some]
  exact ⟨_,rfl⟩

theorem pointChangeOver_map {L M : Type} [Field L] [Field M] [Algebra K L] [Algebra K M] [DecidableEq L] [DecidableEq M]
    (f : L →ₐ[K] M) (P : ((C • W)⁄L).toAffine.Point) :
    pointChangeOver W C M (Affine.Point.map (W' := (C • W).toAffine) f P) =
      Affine.Point.map (W' := W.toAffine) f (pointChangeOver W C L P) := by
  cases P with
  | zero =>
    change pointChangeOver W C M ((Affine.Point.map (W' := (C • W).toAffine) f) 0) =
      (Affine.Point.map (W' := W.toAffine) f) (pointChangeOver W C L 0)
    rw [map_zero,map_zero,map_zero,map_zero]
  | some x y h =>
    obtain ⟨h',he⟩ := pointChangeOver_some W C h
    rw [he]
    change pointChangeOver W C M (.some (f x) (f y) _) = .some _ _ _
    obtain ⟨h'',hh⟩ := pointChangeOver_some W C (L := M) (by
      exact (Affine.baseChange_nonsingular (C • W).toAffine f.injective x y).mpr h)
    rw [hh,Affine.Point.some.injEq]
    simp [map_add,map_mul,map_pow,AlgHom.commutes]

/-- When the lower equation already lives over the base, the rational
point map is compatible with the group isomorphism. -/
theorem pointChangeOver_baseChange {L : Type} [Field L] [Algebra K L] [DecidableEq L]
    (P : (C • W).toAffine.Point) :
    pointChangeOver W C L (Affine.Point.baseChange (W' := (C • W).toAffine) K L P) =
      Affine.Point.baseChange (W' := W.toAffine) K L (Affine.Point.equivVariableChange W C P) := by
  cases P with
  | zero =>
    change pointChangeOver W C L ((Affine.Point.baseChange (W' := (C • W).toAffine) K L) 0) =
      (Affine.Point.baseChange (W' := W.toAffine) K L) (Affine.Point.equivVariableChange W C 0)
    simp only [map_zero]
    rfl
  | some x y h =>
    rw [Affine.Point.equivVariableChange_some]
    change pointChangeOver W C L (.some (algebraMap K L x) (algebraMap K L y) _) = .some _ _ _
    obtain ⟨h',he⟩ := pointChangeOver_some W C (L := L) (by
      exact (Affine.baseChange_nonsingular (C • W).toAffine (Algebra.ofId K L).injective x y).mpr h)
    erw [he,Affine.Point.some.injEq]
    simp only [map_add,map_mul,map_pow,Algebra.ofId_apply,and_self]

end SelmerRank
