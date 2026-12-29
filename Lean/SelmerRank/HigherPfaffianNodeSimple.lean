import SelmerRank.HigherPfaffianNodeChange

/-! The nonvanishing adjugate persists under every invertible change of residue coordinates. The first quadratic column can be kept zero under the changes that fix the marked line. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix NumberField
open scoped NumberField MatrixGroups
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

def NodeSimple (x : Fin 50 → F) : Prop :=
  ∀ (G H : M), G.det ≠ 0 → H.det ≠ 0 →
    (pfaffianDiscriminantMatrix (pfaffianVectorTransform x G H)).adjugate ≠ 0

def NodeMarked (x : Fin 50 → F) : Prop :=
  pfaffianDiscriminantMatrix x *ᵥ quadraticVec (Pi.single 0 1) = 0

theorem node_simple_change (h₂ : (2:F) ≠ 0) (x : Fin 50 → F) (h : NodeSimple x)
    (A B : M) (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    NodeSimple (pfaffianVectorTransform x A B) := by
  intro G H hg hh
  rw [pfaffianVectorTransform_mul_two_ne_zero h₂]
  exact h _ _ (by rw [det_mul]; exact mul_ne_zero ha hg) (by rw [det_mul]; exact mul_ne_zero hb hh)

theorem node_simple_adj (x : Fin 50 → F) (h : NodeSimple x) :
    (pfaffianDiscriminantMatrix x).adjugate ≠ 0 := by
  simpa only [pfaffianVectorTransform_one] using h 1 1 (by simp) (by simp)

theorem node_marked_change_field (h₂ : (2:F) ≠ 0) (x : Fin 50 → F)
    (h : NodeSimple x) (hm : NodeMarked x) (G H : M) (hg : G.det ≠ 0) (hc : G.col 0 = Pi.single 0 1) :
    NodeMarked (pfaffianVectorTransform x G H) := by
  have hd : pfaffianDiscriminant x = 0 := by
    by_contra hn
    have he := eq_zero_of_mulVec_eq_zero hn hm
    exact (one_ne_zero : (1:F) ≠ 0) (by simpa [quadraticVec,pfaffianQuadraticMonomial] using congrFun he 0)
  obtain ⟨k,r,hr⟩ := node_column_nonzero x (node_simple_adj x h)
  obtain ⟨c,he⟩ := node_column_scalar x k r _ hm (by simp)
  have hn : c ≠ 0 := fun e => hr (by rw [he,e,zero_smul])
  have hz := node_expression_zero x hd h₂ G H k r
  rw [node_expression_field,he,←hc,show G.col 0 = G *ᵥ Pi.single 0 1 by simp,
    mulVec_smul,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,smul_smul] at hz
  have hq : quadraticVec ((c * G.det) • Pi.single 0 1) =
      (c * G.det)^2 • quadraticVec (Pi.single 0 (1:F)) := by
    funext i
    simp only [quadraticVec,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hq,mulVec_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (mul_ne_zero hn hg))


variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)

theorem node_simple_residue (x : Fin 50 → O) (hn : pfaffianDiscriminant x ≠ 0)
    (ho : localNatOrder v (pfaffianDiscriminant x) = 1) : NodeSimple (φ ∘ x) := by
  intro G H hg hh
  obtain ⟨A,hA⟩ := QuadricIntegralChart.gl_lift φ (QuadricIntegralLift.residue_unit v)
    IsLocalRing.residue_surjective 5 (GeneralLinearGroup.mk'' G (isUnit_iff_ne_zero.mpr hg))
  obtain ⟨B,hB⟩ := QuadricIntegralChart.gl_lift φ (QuadricIntegralLift.residue_unit v)
    IsLocalRing.residue_surjective 5 (GeneralLinearGroup.mk'' H (isUnit_iff_ne_zero.mpr hh))
  have ha := (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  have hb := (Matrix.isUnit_iff_isUnit_det _).mp B.isUnit
  let y := pfaffianActionMatrix A.val B.val *ᵥ x
  have he : (fun i => φ (y i)) = pfaffianVectorTransform (φ ∘ x) G H := by
    rw [← pfaffianActionMatrix_field,← show A.val.map φ = G from congrArg (fun z : GL N k => z.val) hA,
      ← show B.val.map φ = H from congrArg (fun z : GL N k => z.val) hB]
    exact pfaffianActionVector_map _ _ _ _
  have hd : pfaffianDiscriminant y = (A.val.det * B.val.det^2)^12 * pfaffianDiscriminant x :=
    pfaffianActionMatrix_charZero_relative pfaffian_relative x A.val B.val ha.ne_zero hb.ne_zero
  have ht := (ha.mul (hb.pow 2)).pow 12
  have hy : pfaffianDiscriminant y ≠ 0 := hd.symm ▸ mul_ne_zero ht.ne_zero hn
  have ho' : localNatOrder v (pfaffianDiscriminant y) = 1 := by
    rw [hd,localNatOrder_mul_of_ne_zero v _ _ ht.ne_zero hn,ho]
    have hz : localNatOrder v ((A.val.det * B.val.det^2)^12) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hp
      have hf := (localResidueIdeal_iff v 1 _).mpr (Or.inr hp)
      rw [localResidueIdeal_one,← IsLocalRing.residue_eq_zero_iff] at hf
      exact (ht.map φ).ne_zero hf
    rw [hz,zero_add]
  rw [← he,pfaffianDiscriminantMatrix_map]
  exact node_adjugate_residue v _ hy ho'

end SelmerRank.HigherRecord
