import SelmerRank.TwistArithmetic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank

variable (K : Type) [Field K] [NumberField K]

/-- The result of Stoll, EllipticCurves/VariableChange.lean,
Point.equivVariableChange (pin 3e6f71825694c8f75729b61c4f565d3355f48857),
expressed as existence of the additive equivalence on the pinned Mathlib. -/
def PointChangeInput : Prop :=
  ∀ (W : WeierstrassCurve K) (_ : W.IsElliptic) (C : VariableChange K),
    Nonempty ((C • W).toAffine.Point ≃+ W.toAffine.Point)

/-- Stoll, EllipticCurves/MordellWeil.lean, fg_point_of_numberField,
using AddGroup.FG in the pinned Mathlib API. -/
def MordellWeilInput : Prop :=
  ∀ (W : WeierstrassCurve K) (_ : W.IsElliptic), AddGroup.FG W.toAffine.Point

/-- The actual group of rational points of a representative of the class. -/
abbrev ClassPoints (E : IsoClass K) := (shortCurve E.out).toAffine.Point

/-- The Mordell–Weil rank, using the canonical integer-module structure
of the additive point group. -/
def classRank (E : IsoClass K) : ℕ := Module.finrank ℤ (ClassPoints K E)

theorem pointEquiv_of_scale (h : PointChangeInput K) {p q : Pair K}
    (hpq : (scale K 2).r p q) :
    Nonempty ((shortCurve p).toAffine.Point ≃+ (shortCurve q).toAffine.Point) := by
  obtain ⟨C,hC⟩ := (short_equiv_iff p q).mpr hpq
  obtain ⟨e⟩ := h (shortCurve p) inferInstance C
  exact ⟨hC ▸ e.symm⟩

theorem classRank_mk (h : PointChangeInput K) (p : Pair K) :
    classRank K (Quotient.mk (scale K 2) p) = Module.finrank ℤ (shortCurve p).toAffine.Point := by
  obtain ⟨e⟩ := pointEquiv_of_scale K h
    (Quotient.exact (Quotient.out_eq (Quotient.mk (scale K 2) p)))
  exact e.toIntLinearEquiv.finrank_eq

theorem classPoints_fg (h : MordellWeilInput K) (E : IsoClass K) :
    AddGroup.FG (ClassPoints K E) :=
  h (shortCurve E.out) inferInstance

section Quotients

variable (G : Type) [AddCommGroup G]

/-- The quotient of an additive group by the image of multiplication by m. -/
abbrev DivisionQuotient (m : ℕ) :=
  G ⧸ (nsmulAddMonoidHom (α := G) m).range

/-- Quotienting a finitely generated group by its torsion gives a free
integer-module of the same rank. Reduction modulo m on that free group
gives a lower bound on the size of G/mG. -/
theorem pow_rank_le_divisionQuotient [AddGroup.FG G] {m : ℕ} (hm : 0 < m) :
    Finite (DivisionQuotient G m) ∧
      m ^ Module.finrank ℤ G ≤ Nat.card (DivisionQuotient G m) := by
  let : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let Q := G ⧸ Submodule.torsion ℤ G
  let f : G →+ Q := (Submodule.torsion ℤ G).mkQ.toAddMonoidHom
  have hf : Function.Surjective f := (Submodule.torsion ℤ G).mkQ_surjective
  let : Module.Finite ℤ Q := inferInstance
  let : Module.IsTorsionFree ℤ Q := inferInstance
  let : Module.Free ℤ Q := inferInstance
  have hr : Module.finrank ℤ Q = Module.finrank ℤ G :=
    finrank_quotient_eq_of_le_torsion le_rfl
  have hcard : Nat.card (DivisionQuotient Q m) = m ^ Module.finrank ℤ G := by
    rw [← AddSubgroup.index_eq_card, AddSubgroup.index_range_nsmul, hr]
  let : Finite (DivisionQuotient Q m) := Nat.finite_of_card_ne_zero (by
    rw [hcard]; positivity)
  have hle : (nsmulAddMonoidHom (α := G) m).range ≤
      ((nsmulAddMonoidHom (α := Q) m).range).comap f := by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x, by simp⟩
  let g := QuotientAddGroup.map (nsmulAddMonoidHom (α := G) m).range
    (nsmulAddMonoidHom (α := Q) m).range f hle
  have hg : Function.Surjective g :=
    QuotientAddGroup.map_surjective_of_surjective _ _ _
      (QuotientAddGroup.mk_surjective.comp hf) hle
  let : Finite (DivisionQuotient G m) := by
    apply AddCommGroup.finite_of_fg_isAddTorsion
    intro a
    induction a using QuotientAddGroup.induction_on with
    | _ x =>
      apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      refine ⟨m,hm,?_⟩
      change m • (QuotientAddGroup.mk' _ x : DivisionQuotient G m) = 0
      rw [← map_nsmul (QuotientAddGroup.mk' _)]
      change (QuotientAddGroup.mk (s := (nsmulAddMonoidHom (α := G) m).range)
        (m • x)) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨x,rfl⟩
  exact ⟨inferInstance, hcard ▸ Nat.card_le_card_of_surjective g hg⟩

end Quotients

/-- Once an actual Kummer injection is provided, its domain is the quotient
of the rational point group and the rank bound follows without Sha finiteness. -/
theorem rank_bound_of_kummer (hMW : MordellWeilInput K)
    (E : IsoClass K) {m : ℕ} (hm : 0 < m) (Sel : Type) [Finite Sel]
    (kummer : DivisionQuotient (ClassPoints K E) m → Sel)
    (hinj : Function.Injective kummer) :
    m ^ classRank K E ≤ Nat.card Sel := by
  let := classPoints_fg K hMW E
  obtain ⟨_, hcard⟩ := pow_rank_le_divisionQuotient (ClassPoints K E) hm
  exact hcard.trans (Nat.card_le_card_of_injective kummer hinj)

end SelmerRank
