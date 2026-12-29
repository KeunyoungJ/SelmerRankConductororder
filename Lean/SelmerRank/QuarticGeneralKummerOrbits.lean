import SelmerRank.QuarticGeneralKummer
import SelmerRank.QuarticChartCoordinates

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix Matrix.ProjGenLinGroup WeierstrassCurve MulOpposite
open scoped Classical MatrixGroups

namespace SelmerRank.QuarticPoint
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

abbrev SolubleFiber := {f : quarticInvariantFiber W.a₄ W.a₆ // quarticLocalSoluble f.val}
abbrev SolubleOrbit := QuarticRationalOrbitQuotient W.a₄ W.a₆ quarticLocalSoluble

theorem pointModel_mem (P : W.toAffine.Point) :
    pointModel W P ∈ quarticInvariantFiber W.a₄ W.a₆ := by
  have h : (pointModel W P).I = -48*W.a₄ ∧ (pointModel W P).J = -1728*W.a₆ := by
    cases P with
    | zero => exact trivialQuartic_invariants _ _
    | some x y h => exact pointQuartic_invariants _ _ x y (shortPoint_equation W x y h)
  refine ⟨?_,?_,?_⟩
  · rw [BinaryQuartic.normalizedA,h.1]; ring
  · rw [BinaryQuartic.normalizedB,h.2]; ring
  · have hn := canonical_nonsingular W
    rw [canonical,BinaryQuartic.nonsingular,(trivialQuartic_invariants _ _).1,
      (trivialQuartic_invariants _ _).2] at hn
    rwa [BinaryQuartic.nonsingular,h.1,h.2]

omit [W.IsElliptic] [W.IsShortNF] [CharZero F] in
theorem pointModel_soluble (P : W.toAffine.Point) : quarticLocalSoluble (pointModel W P) := by
  cases P with
  | zero =>
    exact ⟨1,0,0,Or.inl one_ne_zero,by simp [pointModel,canonical,trivialQuartic,BinaryQuartic.eval]⟩
  | some x y h =>
    exact ⟨1,0,1,Or.inl one_ne_zero,by simp [pointModel,pointQuartic,BinaryQuartic.eval]⟩

def pointFiber (P : W.toAffine.Point) : SolubleFiber W :=
  ⟨⟨pointModel W P,pointModel_mem W P⟩,pointModel_soluble W P⟩

theorem solubleFiber_normalForm (f : SolubleFiber W) :
    ∃ (P : W.toAffine.Point) (g : GL (Fin 2) F), f.val.val.transform g.val = pointModel W P := by
  obtain ⟨g,hg,he⟩ := quarticLocalSoluble_normalForm _ f.val.property.2.2 f.property
  rw [f.val.property.1,f.val.property.2.1] at he
  rcases he with he|⟨x,y,hxy,he⟩
  · exact ⟨0,GeneralLinearGroup.mkOfDetNeZero g hg,he⟩
  · have hn : W.toAffine.Nonsingular x y := by
      apply Affine.equation_iff_nonsingular.mp
      apply (Affine.equation_iff _ _).mpr
      simpa [W.a₁_of_isShortNF,W.a₂_of_isShortNF,W.a₃_of_isShortNF] using hxy
    exact ⟨Affine.Point.some x y hn,GeneralLinearGroup.mkOfDetNeZero g hg,he⟩

def pointOrbit (P : W.toAffine.Point) : SolubleOrbit W :=
  Quotient.mk _ (pointFiber W P)

theorem pointOrbit_eq_iff (P Q : W.toAffine.Point) :
    pointOrbit W P = pointOrbit W Q ↔
      P-Q ∈ (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range := by
  rw [←pointModel_equivalent_iff]
  constructor
  · intro he
    obtain ⟨g,hg⟩ := Quotient.exact he
    exact ⟨op (ProjGenLinGroup.mk g),by rw [quarticProjective_smul_mk]; exact hg⟩
  · rintro ⟨g,hg⟩
    exact Quotient.sound ⟨quarticProjectiveRepresentative g.unop,hg⟩

def quotientToOrbit : DivisionQuotient W.toAffine.Point 2 → SolubleOrbit W :=
  Quotient.lift (pointOrbit W) fun P Q he =>
    (pointOrbit_eq_iff W P Q).mpr (QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.sound he))

theorem quotientToOrbit_bijective : Function.Bijective (quotientToOrbit W) := by
  constructor
  · intro P Q
    induction P using QuotientAddGroup.induction_on with
    | _ P =>
      induction Q using QuotientAddGroup.induction_on with
      | _ Q =>
        intro h
        exact QuotientAddGroup.eq_iff_sub_mem.mpr ((pointOrbit_eq_iff W P Q).mp h)
  · intro q
    induction q using Quotient.inductionOn with
    | _ f =>
      obtain ⟨P,g,hg⟩ := solubleFiber_normalForm W f
      refine ⟨QuotientAddGroup.mk P, Eq.symm ?_⟩
      change Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble) f = pointOrbit W P
      exact Quotient.sound ⟨g,hg⟩

/-- The actual soluble quartic fiber modulo projective equivalence over F. -/
def solubleOrbitEquiv : SolubleOrbit W ≃ DivisionQuotient W.toAffine.Point 2 :=
  (Equiv.ofBijective (quotientToOrbit W) (quotientToOrbit_bijective W)).symm

theorem solubleOrbitEquiv_point (P : W.toAffine.Point) :
    solubleOrbitEquiv W (pointOrbit W P) = QuotientAddGroup.mk P :=
  (solubleOrbitEquiv W).apply_symm_apply (QuotientAddGroup.mk P)

def solubleStabilizerEquiv (f : SolubleFiber W) :
    MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ f.val.val ≃ Torsion W := by
  let P := (solubleFiber_normalForm W f).choose
  let g := (solubleFiber_normalForm W f).choose_spec.choose
  have hg : op (ProjGenLinGroup.mk g) • f.val.val = pointModel W P := by
    rw [quarticProjective_smul_mk]
    exact (solubleFiber_normalForm W f).choose_spec.choose_spec
  exact (MulAction.stabilizerEquivStabilizer hg.symm).toEquiv.trans (pointModelStabilizerEquiv W P)

theorem solubleStabilizer_card (f : SolubleFiber W) :
    Nat.card (MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ f.val.val) = Nat.card (Torsion W) :=
  Nat.card_congr (solubleStabilizerEquiv W f)

end SelmerRank.QuarticPoint
