import SelmerRank.ConductorInvariance

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank

variable {L : Type} [Field L] (A : ValuationSubring L) (W : WeierstrassCurve A) [W.IsElliptic]

/-- Reduction of the projective point [x:y:1]. Integral affine coordinates
reduce coordinatewise; otherwise the specialization is the point at infinity.
The homomorphism assertion is a separate theorem. -/
def pointReduction : (W.map A.subtype).toAffine.Point →
    (W.map (IsLocalRing.residue A)).toAffine.Point
  | .zero => .zero
  | .some x y h =>
    if hxy : x ∈ A ∧ y ∈ A then
      letI : (W.map (IsLocalRing.residue A)).IsElliptic := (isElliptic_iff _).mpr (by
        rw [map_Δ]
        exact ((isElliptic_iff W).mp inferInstance).map _)
      let a : A := ⟨x,hxy.1⟩
      let b : A := ⟨y,hxy.2⟩
      let he : W.toAffine.Equation a b :=
        (Affine.map_equation W.toAffine Subtype.val_injective a b).mp h.1
      .some (IsLocalRing.residue A a) (IsLocalRing.residue A b)
        (Affine.equation_iff_nonsingular.mp (he.map (IsLocalRing.residue A)))
    else .zero

theorem pointReduction_zero : pointReduction A W 0 = 0 := rfl

theorem pointReduction_some_integral {x y : L} (h : (W.map A.subtype).toAffine.Nonsingular x y)
    (hx : x ∈ A) (hy : y ∈ A) :
    ∃ h' : (W.map (IsLocalRing.residue A)).toAffine.Nonsingular
      (IsLocalRing.residue A ⟨x,hx⟩) (IsLocalRing.residue A ⟨y,hy⟩),
      pointReduction A W (.some x y h) = .some _ _ h' := by
  have hh : x ∈ A ∧ y ∈ A := ⟨hx,hy⟩
  simp only [pointReduction,dite_eq_left hh]
  let : (W.map (IsLocalRing.residue A)).IsElliptic := (isElliptic_iff _).mpr (by
    rw [map_Δ]
    exact ((isElliptic_iff W).mp inferInstance).map _)
  exact ⟨Affine.equation_iff_nonsingular.mp
    (((Affine.map_equation W.toAffine Subtype.val_injective (⟨x,hx⟩ : A) (⟨y,hy⟩ : A)).mp h.1).map _),trivial⟩

theorem pointReduction_some_nonintegral {x y : L} (h : (W.map A.subtype).toAffine.Nonsingular x y)
    (hxy : ¬ (x ∈ A ∧ y ∈ A)) :
    pointReduction A W (.some x y h) = 0 := by
  simp [pointReduction,hxy,Affine.Point.zero_def]

section Inertia

variable {F : Type} [Field F] [Algebra F L]
    (σ : A.inertiaSubgroup F)

theorem inertia_mem_valuationRing_iff (x : L) : σ.val.val x ∈ A ↔ x ∈ A := by
  constructor
  · intro h
    have hh := (A.subMulAction F).smul_mem σ.val⁻¹ h
    change σ.val.val⁻¹ (σ.val.val x) ∈ A at hh
    change σ.val.val.symm (σ.val.val x) ∈ A at hh
    simpa only [AlgEquiv.symm_apply_apply] using hh
  · intro h
    exact (A.subMulAction F).smul_mem σ.val h

theorem inertia_residue_fixed (a : A) :
    IsLocalRing.residue A (σ.val • a) = IsLocalRing.residue A a := by
  rw [IsLocalRing.ResidueField.residue_smul]
  have h := σ.property
  change MulSemiringAction.toRingAut (A.decompositionSubgroup F) (IsLocalRing.ResidueField A) σ.val = 1 at h
  exact congrArg (fun f : IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField A => f (IsLocalRing.residue A a)) h

theorem inertia_residue_coord (x : L) (hx : x ∈ A) :
    IsLocalRing.residue A ⟨σ.val.val x,(inertia_mem_valuationRing_iff A σ x).mpr hx⟩ =
      IsLocalRing.residue A ⟨x,hx⟩ :=
  inertia_residue_fixed A σ ⟨x,hx⟩

end Inertia

variable {K : Type} [Field K] [NumberField K]

/-- The reduction homomorphism and prime-to-residue-characteristic torsion
in its kernel, Silverman AEC VII.2.1 and VII.3.1 (2nd ed.), applied to the
finite local extensions inside a fixed algebraic closure. The map is the
actual coordinate reduction just defined. -/
def ReductionLawInput (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (v : FinitePrime K) (A : AboveCompletion v) (W : WeierstrassCurve A.val) [W.IsElliptic],
    ∃ ρ : (W.map A.val.subtype).toAffine.Point →+ (W.map (IsLocalRing.residue A.val)).toAffine.Point,
      (∀ P, ρ P = pointReduction A.val W P) ∧
        ∀ (m : ℕ), (m : IsLocalRing.ResidueField A.val) ≠ 0 →
          ∀ P, m • P = 0 → ρ P = 0 → P = 0

end SelmerRank
