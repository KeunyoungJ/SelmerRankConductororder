import SelmerRank.HigherPfaffianNodeResidue
import SelmerRank.HigherPfaffianTransport

/-! Change a marked point to the first coordinate in the residue field
and lift the two basis changes to the local ring. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix NumberField Module
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherRecord
open HigherSiegel HigherLocalModels
local notation "N" => Fin 5
variable {F : Type} [Field F]

theorem node_basis (u : N → F) (hu : u ≠ 0) :
    ∃ G : Matrix N N F, G.det ≠ 0 ∧ G.col 0 = u := by
  obtain ⟨G,hg,hc,_⟩ := pfaffian_kernel_axes ⊤ (by simp) u hu (Submodule.mem_top)
  let σ : Equiv.Perm N := Equiv.swap 0 2
  refine ⟨G * σ.permMatrix F,?_,?_⟩
  · rw [det_mul]
    exact mul_ne_zero hg (by rw [det_permutation]; norm_num [σ])
  · funext i
    rw [←hc]
    simp [Matrix.col, Matrix.mul_apply, Equiv.Perm.permMatrix,←σ.eq_symm_apply,σ]

theorem node_kernel_change (x : Fin 50 → F) (hx : pfaffianDiscriminant x = 0)
    (h₂ : (2:F) ≠ 0)
    (G H : Matrix N N F) (hg : G.det ≠ 0)
    (k : Fin 15) (r : N) (hc : G.col 0 = nodeColumn x k r) :
    pfaffianDiscriminantMatrix (pfaffianVectorTransform x G H) *ᵥ
      quadraticVec (Pi.single 0 1) = 0 := by
  have he := node_expression_zero x hx h₂ G H k r
  rw [node_expression_field,← hc, show G.col 0 = G *ᵥ Pi.single 0 1 by simp,
    mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec] at he
  have hq : quadraticVec (G.det • Pi.single 0 1) = G.det^2 • quadraticVec (Pi.single 0 (1:F)) := by
    funext i
    simp only [quadraticVec,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hq,mulVec_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (pow_ne_zero _ hg)


variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "L" => LocalField v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)
local notation "ι" => (ValuationSubring.subtype (LocalIntegers v))
local instance nodeChangeChar : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem node_lift_matrix (G : Matrix N N k) (hg : G.det ≠ 0) :
    ∃ A : Matrix N N O, A.map φ = G ∧ localGL v (A.map ι) := by
  obtain ⟨A,hA⟩ := QuadricIntegralChart.gl_lift φ (QuadricIntegralLift.residue_unit v)
    IsLocalRing.residue_surjective 5 (GeneralLinearGroup.mk'' G (isUnit_iff_ne_zero.mpr hg))
  exact ⟨A.val,congrArg (fun z : GL N k => z.val) hA,
    localGL_of_integral v A.val ((Matrix.isUnit_iff_isUnit_det _).mp A.isUnit)⟩

theorem node_lift_change (x : Fin 50 → O) (G H : Matrix N N k) (hg : G.det ≠ 0) (hh : H.det ≠ 0) :
    ∃ y : Fin 50 → O, φ ∘ y = pfaffianVectorTransform (φ ∘ x) G H ∧
      (solubleFive (ι ∘ y) → solubleFive (ι ∘ x)) := by
  obtain ⟨A,ha,hA⟩ := node_lift_matrix v G hg
  obtain ⟨B,hb,hB⟩ := node_lift_matrix v H hh
  refine ⟨pfaffianActionMatrix A B *ᵥ x, ?_, ?_⟩
  · rw [←pfaffianActionMatrix_field,←ha,←hb]
    exact pfaffianActionVector_map _ _ _ _
  · intro hs
    have he : ι ∘ (pfaffianActionMatrix A B *ᵥ x) =
        pfaffianVectorTransform (ι ∘ x) (A.map ι) (B.map ι) :=
      (pfaffianActionVector_map _ _ _ _).trans (pfaffianActionMatrix_field _ _ _)
    rw [he] at hs
    exact pf_back v _ _ _ hA hB hs


theorem node_first_nonzero (x : Fin 50 → O)
    (hn : pfaffianDiscriminant x ≠ 0) (ho : localNatOrder v (pfaffianDiscriminant x) ≤ 1) :
    pfaffianCoordinateMatrices (φ ∘ x) 0 ≠ 0 := by
  intro hz
  let p : N → ℤ := ![-1,1,0,0,0]
  have hb : fiveEntryBound v (ι ∘ x) p 0 := by
    intro r i j
    rw [show pfaffianCoordinateMatrices (ι ∘ x) r = _ from
      pfaffianCoordinateMatrices_map x ι r,Matrix.map_apply,Pi.zero_apply,Pi.zero_apply,add_zero,add_zero]
    by_cases h : r = 0
    · subst r
      apply five_residue_bound v
      rw [show φ (pfaffianCoordinateMatrices x 0 i j) =
        pfaffianCoordinateMatrices (φ ∘ x) 0 i j from
        congrFun (congrFun (pfaffianCoordinateMatrices_map x φ 0).symm i) j,hz]
      rfl
    · refine (pfaffianCoordinateMatrices x r i j).property.trans ?_
      rw [← WithZero.exp_zero,WithZero.exp_le_exp]
      fin_cases r <;> norm_num [p]
      exact h rfl
  have he := five_slope v x p 0 hb (by norm_num [p,Fin.sum_univ_five]) hn ho 0
  norm_num [p,Fin.sum_univ_five] at he

theorem node_marked_change (x : Fin 50 → O)
    (hn : pfaffianDiscriminant x ≠ 0) (ho : localNatOrder v (pfaffianDiscriminant x) = 1)
    (h₂ : (2:k) ≠ 0) :
    ∃ y : Fin 50 → O, (solubleFive (ι ∘ y) → solubleFive (ι ∘ x)) ∧
      pfaffianCoordinateMatrices (φ ∘ y) 0 ≠ 0 ∧
      pfaffianDiscriminantMatrix (φ ∘ y) *ᵥ quadraticVec (Pi.single 0 1) = 0 ∧
      (pfaffianDiscriminantMatrix (φ ∘ y)).adjugate ≠ 0 := by
  have hx : pfaffianDiscriminant (φ ∘ x) = 0 := by
    rw [show φ ∘ x = fun i => φ (x i) from rfl,← pfaffianDiscriminant_map,
      IsLocalRing.residue_eq_zero_iff,← localResidueIdeal_one,localResidueIdeal_iff,ho]
    exact Or.inr le_rfl
  have ha : (pfaffianDiscriminantMatrix (φ ∘ x)).adjugate ≠ 0 := by
    rw [show φ ∘ x = fun i => φ (x i) from rfl,pfaffianDiscriminantMatrix_map]
    exact node_adjugate_residue v _ hn ho
  obtain ⟨j,r,hr⟩ := node_column_nonzero _ ha
  obtain ⟨G,hg,hc⟩ := node_basis _ hr
  obtain ⟨A,hA⟩ := QuadricIntegralChart.gl_lift φ (QuadricIntegralLift.residue_unit v)
    IsLocalRing.residue_surjective 5 (GeneralLinearGroup.mk'' G (isUnit_iff_ne_zero.mpr hg))
  have hG : A.val.map φ = G := congrArg (fun z : GL N k => z.val) hA
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  let y := pfaffianActionMatrix A.val 1 *ᵥ x
  have he : φ ∘ y = pfaffianVectorTransform (φ ∘ x) G 1 := by
    rw [←pfaffianActionMatrix_field,←hG,← Matrix.map_one φ (map_zero φ) (map_one φ)]
    exact pfaffianActionVector_map φ A.val 1 x
  have hd : pfaffianDiscriminant y = (A.val.det * (1 : Matrix N N O).det^2)^12 * pfaffianDiscriminant x :=
    pfaffianActionMatrix_charZero_relative pfaffian_relative x A.val 1 hu.ne_zero (by simp)
  have ht := (hu.mul ((show IsUnit (1 : Matrix N N O).det by simp).pow 2)).pow 12
  have hy : pfaffianDiscriminant y ≠ 0 := hd.symm ▸ mul_ne_zero ht.ne_zero hn
  have ho' : localNatOrder v (pfaffianDiscriminant y) = 1 := by
    rw [hd,localNatOrder_mul_of_ne_zero v _ _ ht.ne_zero hn,ho]
    have hz : localNatOrder v ((A.val.det * (1 : Matrix N N O).det^2)^12) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hp
      have hf := (localResidueIdeal_iff v 1 _).mpr (Or.inr hp)
      rw [localResidueIdeal_one,← IsLocalRing.residue_eq_zero_iff] at hf
      exact (ht.map φ).ne_zero hf
    rw [hz,zero_add]
  refine ⟨y,?_,node_first_nonzero v y hy ho'.le,?_,?_⟩
  · intro hs
    have hι : ι ∘ y = pfaffianVectorTransform (ι ∘ x) (A.val.map ι) 1 := by
      rw [← pfaffianActionMatrix_field,← Matrix.map_one ι (map_zero ι) (map_one ι)]
      exact pfaffianActionVector_map ι A.val 1 x
    rw [hι] at hs
    exact pf_back v _ _ _ (localGL_of_integral v _ hu) (localGL_one v) hs
  · rw [he]
    exact node_kernel_change _ hx h₂ G 1 hg j r hc
  · rw [show φ ∘ y = fun i => φ (y i) from rfl,pfaffianDiscriminantMatrix_map]
    exact node_adjugate_residue v _ hy ho'

end SelmerRank.HigherRecord
