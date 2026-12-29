import SelmerRank.LocalSwan
import SelmerRank.GeometricMultiplicationProducts
import SelmerRank.StollVariableChange

/-! Finiteness of the auxiliary division field and the exact torsion size. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

theorem auxiliary_torsion_card {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ) (hp : p = 2 ∨ p = 3) :
    Nat.card {x : W.toAffine.Point // p • x = 0} = p^2 := by
  obtain ⟨C,hC⟩ := W.exists_variableChange_isShortNF
  let e := Affine.Point.equivVariableChange W C
  let : (C • W).IsShortNF := hC
  let : (C • W).IsElliptic := by
    rw [isElliptic_iff,variableChange_Δ]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) W.Δ'.ne_zero)
  let g : {x : (C • W).toAffine.Point // p • x = 0} ≃ {x : W.toAffine.Point // p • x = 0} :=
    ⟨fun x => ⟨e x.val,by rw [←map_nsmul,x.property,map_zero]⟩,
      fun x => ⟨e.symm x.val,by rw [←map_nsmul,x.property,map_zero]⟩,
      fun x => Subtype.ext (e.symm_apply_apply _),fun x => Subtype.ext (e.apply_symm_apply _)⟩
  rw [←Nat.card_congr g]
  exact (shortGeometricMultiplication23five (C • W) p (hp.imp id Or.inl)).2.2

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
local notation "F" => LocalField v
local notation "Ω" => AlgebraicClosure F
local notation "p" => auxiliaryPrime v
local notation "L" => localDivisionField v W

theorem auxiliary_prime_cases : p = 2 ∨ p = 3 := by
  unfold auxiliaryPrime
  split <;> simp

theorem local_torsion_card (hW : W.Δ ≠ 0) :
    Nat.card {x : (W⁄Ω).toAffine.Point // p • x = 0} = p^2 := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hW)
  let : (W⁄Ω).IsElliptic := by
    change (W.map (algebraMap F Ω)).IsElliptic
    infer_instance
  exact auxiliary_torsion_card _ _ (auxiliary_prime_cases v)

theorem local_torsion_coordinates_finite (hW : W.Δ ≠ 0) :
    (localTorsionCoordinates v W).Finite := by
  let T := {x : (W⁄Ω).toAffine.Point // p • x = 0}
  let : Finite T := Nat.finite_of_card_ne_zero (by rw [local_torsion_card v W hW]
                                                   exact pow_ne_zero _ (auxiliaryPrime_spec v).1.ne_zero)
  let e : (W⁄Ω).toAffine.Point → Ω × Ω := fun x => match x with
    | .zero => (0,0)
    | .some a b _ => (a,b)
  refine ((Set.finite_range (fun x : T => (e x.val).1)).union
    (Set.finite_range (fun x : T => (e x.val).2))).subset ?_
  rintro z ⟨x,y,h,ht,hz⟩
  rcases hz with hz|hz
  · exact Or.inl ⟨⟨.some x y h,ht⟩,hz.symm⟩
  · exact Or.inr ⟨⟨.some x y h,ht⟩,hz.symm⟩

theorem local_division_field_finite (hW : W.Δ ≠ 0) :
    FiniteDimensional (LocalField v) (localDivisionField v W) := by
  let : Finite (localTorsionCoordinates v W) := (local_torsion_coordinates_finite v W hW).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _


def localTorsionMap :
    {x : (W⁄L).toAffine.Point // p • x = 0} → {x : (W⁄Ω).toAffine.Point // p • x = 0} :=
  fun x => ⟨Affine.Point.map (W' := W.toAffine) (L).val x.val,by rw [←map_nsmul,x.property,map_zero]⟩

theorem local_torsion_map_bijective : Function.Bijective (localTorsionMap v W) := by
  have hi := Affine.Point.map_injective (W' := W.toAffine) (L).val
  refine ⟨fun x y he => Subtype.ext (hi (congrArg Subtype.val he)),?_⟩
  rintro ⟨P,hP⟩
  cases P with
  | zero => exact ⟨⟨0,by simp⟩,Subtype.ext (map_zero _)⟩
  | some x y h =>
    have hx : x ∈ L := IntermediateField.subset_adjoin _ _ ⟨x,y,h,hP,Or.inl rfl⟩
    have hy : y ∈ L := IntermediateField.subset_adjoin _ _ ⟨x,y,h,hP,Or.inr rfl⟩
    let a : L := ⟨x,hx⟩
    let b : L := ⟨y,hy⟩
    have hn : (W⁄L).toAffine.Nonsingular a b := by
      apply ((W⁄L).toAffine.baseChange_nonsingular (Algebra.ofId L Ω).injective a b).mp
      change ((W⁄L).baseChange Ω).toAffine.Nonsingular a.val b.val
      have he : (W⁄L)⁄Ω = W⁄Ω := map_baseChange W (Algebra.ofId L Ω)
      rw [he]
      exact h
    refine ⟨⟨.some a b hn,?_⟩,rfl⟩
    apply hi
    rw [map_nsmul,map_zero]
    exact hP

theorem local_division_torsion_card (hW : W.Δ ≠ 0) :
    Nat.card {x : (W⁄L).toAffine.Point // p • x = 0} = p^2 :=
  (Nat.card_congr (Equiv.ofBijective _ (local_torsion_map_bijective v W))).trans (local_torsion_card v W hW)

end SelmerRank.HigherRecord

