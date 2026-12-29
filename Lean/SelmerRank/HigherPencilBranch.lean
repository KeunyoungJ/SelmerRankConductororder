import SelmerRank.HigherPencilKernel
import SelmerRank.HigherTransporter
import SelmerRank.QuarticTorsionBridge
import SelmerRank.GeometricTwoPowerCard

/-! A half of a geometric two-torsion point acts on infinity.
The resulting branch is independent of the half. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix MulOpposite WeierstrassCurve MulAction
open scoped Classical MatrixGroups NumberField
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup HigherWeilNormalized
attribute [local instance] QuadricAdelicAction.action
variable {K : Type} [Field K] [NumberField K]
local notation "L" => AlgebraicClosure K

abbrev FourTranslation (p : Pair K) :=
  TranslationData (shortCurve p) 4 (GroupFour K) (GroupFour L) (Fin 20 → K) (Fin 20 → L)

def pencilBase (p : Pair K) : Fin 2 → L :=
  ![algebraMap K L p.val.1,algebraMap K L p.val.2]

variable (p : Pair K) (D : FourTranslation p)

theorem pencil_regular : regular (pencilBase p) := by
  intro h
  apply p.property
  apply (algebraMap K L).injective
  rw [map_add,map_mul,map_mul,map_pow,map_pow,map_ofNat,map_ofNat,map_zero]
  exact h

theorem pencil_half (P : GeometricTorsion (shortCurve p) 2) :
    ∃ Q : GeometricTorsion (shortCurve p) 4, 2 • Q.val = P.val := by
  obtain ⟨Q,hQ⟩ := geometricMultiplication_two (shortCurve p) P.val
  exact ⟨⟨Q,by rw [show (4:ℕ) = 2*2 by rfl,mul_nsmul,hQ,P.property]⟩,hQ⟩

def pencilHalf (P : GeometricTorsion (shortCurve p) 2) := (pencil_half p P).choose

theorem pencil_half_spec (P : GeometricTorsion (shortCurve p) 2) :
    2 • (pencilHalf p P).val = P.val := (pencil_half p P).choose_spec

def pencilTranslation (Q : GeometricTorsion (shortCurve p) 4) :=
  pencilMap (D.ρ Q).val

theorem pencil_add (Q R : GeometricTorsion (shortCurve p) 4) :
    pencilTranslation p D (torsionAdd Q R) = pencilTranslation p D Q * pencilTranslation p D R := by
  rw [pencilTranslation,D.add,map_mul]
  rfl

theorem pencil_double (Q : GeometricTorsion (shortCurve p) 4) :
    (D.ρ (torsionAdd Q Q)).val = (D.ρ Q).val * (D.ρ Q).val := D.add Q Q

variable (hD : D.v = sectionFour (pencilBase p))

include hD in
theorem pencil_trivial (Q : GeometricTorsion (shortCurve p) 4) :
    pencilTranslation p D Q = 1 ↔ 2 • Q.val = 0 := by
  have hf : (D.ρ Q).val • sectionFour (pencilBase p) = sectionFour (pencilBase p) := by
    rw [←hD]
    exact (D.ρ Q).property
  have he : torsionAdd Q Q = torsionZero (shortCurve p) 4 ↔ 2 • Q.val = 0 := by
    rw [two_nsmul]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  constructor
  · intro h
    have hd := discr_four (sectionFour (pencilBase p)) (by rw [invFour_section]; exact pencil_regular p)
    have hs := pencil_kernel_square _ hd _ hf h
    apply he.mp
    apply D.ρ.injective
    apply Subtype.ext
    rw [D.add,translation_one,hs]
  · intro h
    obtain ⟨R,hR⟩ := pencil_half p ⟨Q.val,h⟩
    have hr : torsionAdd R R = Q := Subtype.ext (by change R.val + R.val = Q.val; rw [←two_nsmul]; exact hR)
    have hfr : (D.ρ R).val • sectionFour (pencilBase p) = sectionFour (pencilBase p) := by
      rw [←hD]
      exact (D.ρ R).property
    rw [←hr,pencil_add]
    exact pencil_square (pencilBase p) (geometricCanonicalQuartic_nonsingular p) (D.ρ R).val hfr

include hD in
theorem pencil_equal (Q R : GeometricTorsion (shortCurve p) 4) :
    pencilTranslation p D Q = pencilTranslation p D R ↔ 2 • Q.val = 2 • R.val := by
  let T : GeometricTorsion (shortCurve p) 4 := ⟨Q.val - R.val,by rw [nsmul_sub,Q.property,R.property,sub_self]⟩
  have he : torsionAdd T R = Q := Subtype.ext (sub_add_cancel _ _)
  rw [← he,pencil_add,mul_eq_right,pencil_trivial p D hD]
  change 2 • (Q.val-R.val) = 0 ↔ 2 • ((Q.val-R.val)+R.val) = 2 • R.val
  rw [sub_add_cancel,nsmul_sub,sub_eq_zero]


include hD in
theorem pencil_translation_fixes (Q : GeometricTorsion (shortCurve p) 4) :
    op (pencilTranslation p D Q) • geometricCanonicalQuartic p = geometricCanonicalQuartic p := by
  have hf : (D.ρ Q).val • sectionFour (pencilBase p) = sectionFour (pencilBase p) := by
    rw [←hD]
    exact (D.ρ Q).property
  exact pencil_fixes (pencilBase p) (D.ρ Q).val hf

def pencilBranchMap (hD : D.v = sectionFour (pencilBase p))
    (P : GeometricTorsion (shortCurve p) 2) :
    stabilizer (PGL(Fin 2,L))ᵐᵒᵖ (geometricCanonicalQuartic p) :=
  ⟨op (pencilTranslation p D (pencilHalf p P)),pencil_translation_fixes p D hD _⟩

include hD in
theorem pencil_branch_injective : Function.Injective (pencilBranchMap p D hD) := by
  intro P Q h
  have he := congrArg (fun t => t.val.unop) h
  change pencilTranslation p D (pencilHalf p P) = pencilTranslation p D (pencilHalf p Q) at he
  rw [pencil_equal p D hD,pencil_half_spec,pencil_half_spec] at he
  exact Subtype.ext he

include hD in
theorem pencil_branch_bijective : Function.Bijective (pencilBranchMap p D hD) := by
  let A := GeometricTorsion (shortCurve p) 2
  let B := stabilizer (PGL(Fin 2,L))ᵐᵒᵖ (geometricCanonicalQuartic p)
  have ha : Nat.card A = 4 := geometricTwoTorsion_card _
  have hb : Nat.card B = 4 := (trivialQuarticStabilizer_card _ _ (geometricCanonicalQuartic_nonsingular p)).2
  let : Finite A := Nat.finite_of_card_ne_zero (ha.trans_ne (by decide))
  let : Finite B := Nat.finite_of_card_ne_zero (hb.trans_ne (by decide))
  let : Fintype A := Fintype.ofFinite _
  let : Fintype B := Fintype.ofFinite _
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨pencil_branch_injective p D hD,?_⟩
  rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card]
  exact ha.trans hb.symm


def pencilBranch (hD : D.v = sectionFour (pencilBase p)) :
    GeometricTorsion (shortCurve p) 2 ≃ (geometricCanonicalQuartic p).projectiveRoots :=
  (Equiv.ofBijective (pencilBranchMap p D hD) (pencil_branch_bijective p D hD)).trans
    (Equiv.ofBijective _ (trivialQuarticStabilizerRoot_bijective _ _ (geometricCanonicalQuartic_nonsingular p)))

include hD in
theorem pencil_branch_value (P : GeometricTorsion (shortCurve p) 2)
    (Q : GeometricTorsion (shortCurve p) 4) (hQ : 2 • Q.val = P.val) :
    (pencilBranch p D hD P).val =
      projectiveLineGLMap (quarticProjectiveRepresentative (pencilMap (D.ρ Q).val)) (projectiveInfinity L) := by
  have he : pencilMap (D.ρ (pencilHalf p P)).val = pencilMap (D.ρ Q).val :=
    (pencil_equal p D hD _ _).mpr ((pencil_half_spec p P).trans hQ.symm)
  change projectiveLineGLMap (quarticProjectiveRepresentative (pencilMap (D.ρ (pencilHalf p P)).val))
    (projectiveInfinity L) = _
  rw [he]


omit [NumberField K] in
theorem pencil_galois (σ : GaloisAut K) (g : GroupFour L) (x : ProjectiveLinePoint L) :
    projectiveLineGaloisMap σ (projectiveLineGLMap (quarticProjectiveRepresentative (pencilMap g)) x) =
      projectiveLineGLMap (quarticProjectiveRepresentative (pencilMap (liftGroup σ.toRingHom g)))
        (projectiveLineGaloisMap σ x) := by
  rw [projectiveLineGaloisMap_GLMap]
  apply projectiveLineGLMap_eq_of_mk
  obtain ⟨a,rfl⟩ := project_surjective g
  rw [quarticProjectiveRepresentative_spec]
  change ProjGenLinGroup.mk (GeneralLinearGroup.map σ.toRingHom (quarticProjectiveRepresentative
      (pencilMap (project a)))) = pencilMap (project (liftKernel σ.toRingHom a))
  rw [pencil_project,pencil_project]
  obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp
    (quarticProjectiveRepresentative_spec (ProjGenLinGroup.mk a.val.1)).symm
  rw [←hu,map_mul,map_mul,GeneralLinearGroup.map_scalar,ProjGenLinGroup.mk_scalar,mul_one]
  rfl

include hD in
theorem pencil_branch_galois (hγ : ∀ σ : GaloisAut K, D.γ σ = liftGroup σ.toRingHom)
    (σ : GaloisAut K) (P : GeometricTorsion (shortCurve p) 2) :
    projectiveLineGaloisMap σ (pencilBranch p D hD P).val =
      (pencilBranch p D hD ⟨galoisPointMap (shortCurve p) σ P.val,
        by rw [←map_nsmul,P.property,map_zero]⟩).val := by
  let Q := pencilHalf p P
  let Q' : GeometricTorsion (shortCurve p) 4 := ⟨galoisPointMap (shortCurve p) σ Q.val,
    by rw [←map_nsmul,Q.property,map_zero]⟩
  have hQ : 2 • Q'.val = galoisPointMap (shortCurve p) σ P.val := by
    rw [show Q'.val = _ from rfl,←map_nsmul,pencil_half_spec]
  rw [pencil_branch_value p D hD P Q (pencil_half_spec p P),
    pencil_branch_value p D hD _ Q' hQ,pencil_galois,projectiveLineGaloisMap_infinity,← hγ]
  rw [D.galois]


include hD in
theorem pencil_branch_shift (Q : GeometricTorsion (shortCurve p) 4)
    (P : GeometricTorsion (shortCurve p) 2) (R : GeometricTorsion (shortCurve p) 2)
    (hR : R.val = 2 • Q.val + P.val) :
    (pencilBranch p D hD R).val =
      projectiveLineGLMap (quarticProjectiveRepresentative (pencilMap (D.ρ Q).val))
        (pencilBranch p D hD P).val := by
  let T := torsionAdd Q (pencilHalf p P)
  have ht : 2 • T.val = R.val := by
    change 2 • (Q.val + (pencilHalf p P).val) = _
    rw [nsmul_add,pencil_half_spec,hR]
  rw [pencil_branch_value p D hD R T ht,pencil_branch_value p D hD P _ (pencil_half_spec p P)]
  change projectiveLineGLMap (quarticProjectiveRepresentative
    (pencilMap (D.ρ (torsionAdd Q (pencilHalf p P))).val)) _ = _
  rw [D.add,pencil_value_mul]

end SelmerRank.HigherSiegel
