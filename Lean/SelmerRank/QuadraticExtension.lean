import SelmerRank.RamifiedQuadraticField
import SelmerRank.DivisionField

set_option autoImplicit false
noncomputable section
open Polynomial WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank

variable {F : Type} [Field F] [CharZero F] (d : Fˣ)

def quadraticPolynomial : F[X] := X^2-C (d:F)

omit [CharZero F] in
theorem quadraticPolynomial_irreducible (h : ∀ r : F, r^2 ≠ (d:F)) :
    Irreducible (quadraticPolynomial d) :=
  (X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two).mpr h

abbrev QuadraticField (_h : ∀ r : F, r^2 ≠ (d:F)) := AdjoinRoot (quadraticPolynomial d)

variable (h : ∀ r : F, r^2 ≠ (d:F))
instance : Field (QuadraticField d h) :=
  @AdjoinRoot.instField F _ (quadraticPolynomial d) ⟨quadraticPolynomial_irreducible d h⟩

instance : Algebra F (QuadraticField d h) := by unfold QuadraticField; infer_instance

omit [CharZero F] in
theorem quadraticField_finrank : Module.finrank F (QuadraticField d h) = 2 := by
  let h' := quadraticPolynomial_irreducible d h
  have hb := (AdjoinRoot.powerBasis h'.ne_zero).finrank
  rw [AdjoinRoot.powerBasis_dim,quadraticPolynomial,natDegree_X_pow_sub_C] at hb
  exact hb

instance : FiniteDimensional F (QuadraticField d h) :=
  Module.finite_of_finrank_pos (by rw [quadraticField_finrank]; decide)

instance : IsGalois F (QuadraticField d h) := by
  let : Fact (Irreducible (quadraticPolynomial d)) := ⟨quadraticPolynomial_irreducible d h⟩
  have hζ : (primitiveRoots 2 F).Nonempty :=
    ⟨-1,(mem_primitiveRoots (by decide)).mpr (IsPrimitiveRoot.neg_one 0 (by decide))⟩
  let : IsSplittingField F (QuadraticField d h) (X^2-C (d:F)) :=
    isSplittingField_AdjoinRoot_X_pow_sub_C hζ (quadraticPolynomial_irreducible d h)
  exact isGalois_of_isSplittingField_X_pow_sub_C hζ (quadraticPolynomial_irreducible d h) (QuadraticField d h)

def quadraticRoot : QuadraticField d h := AdjoinRoot.root (quadraticPolynomial d)

omit [CharZero F] in
theorem quadraticRoot_sq : (quadraticRoot d h)^2 = algebraMap F (QuadraticField d h) (d:F) := by
  have he := AdjoinRoot.eval₂_root (quadraticPolynomial d)
  rw [quadraticPolynomial,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero] at he
  exact he

abbrev quadraticNormQuotient (W : WeierstrassCurve F) :=
  W.toAffine.Point ⧸ (ellipticNorm (L:=QuadraticField d h) W).range

theorem quadraticNormQuotient_two_kills (W : WeierstrassCurve F) (x : quadraticNormQuotient d h W) :
    2 • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ P =>
    change 2 • QuotientAddGroup.mk' _ P = 0
    rw [← map_nsmul]
    apply QuotientAddGroup.eq_zero_iff (2 • P) |>.mpr
    refine ⟨finiteExtensionPointMap (L:=QuadraticField d h) W P,?_⟩
    rw [ellipticNorm_of_base,quadraticField_finrank]

def quadraticNormDimension (W : WeierstrassCurve F) : ℕ :=
  let : Module (ZMod 2) (quadraticNormQuotient d h W) :=
    AddCommGroup.zmodModule (quadraticNormQuotient_two_kills d h W)
  Module.finrank (ZMod 2) (quadraticNormQuotient d h W)

def localNormIndex (W : WeierstrassCurve F) : ℕ :=
  if h : ∀ r : F, r^2 ≠ (d:F) then quadraticNormDimension d h W else 0

theorem localNormIndex_split (W : WeierstrassCurve F) (r : F) (hr : r^2 = (d:F)) :
    localNormIndex d W = 0 := by
  unfold localNormIndex
  rw [dite_eq_right (fun hh => hh r hr)]

end SelmerRank
