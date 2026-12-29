import SelmerRank.HigherFiveSlope
import SelmerRank.HigherPfaffianAxes
import SelmerRank.PfaffianProjectiveGeometry
import SelmerRank.PfaffianRelativePair
import SelmerRank.QuadricIntegralLift

/-! A low-discriminant model cannot have three independent members
of its residue span with a common kernel vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Matrix NumberField Module
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherRecord

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "F" => LocalField v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)
local notation "V" => localValuation v
local instance fiveRankChar : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem five_residue_bound (x : O) (hx : φ x = 0) :
    V (x : F) ≤ WithZero.exp (-1) := by
  rw [IsLocalRing.residue_eq_zero_iff,←localResidueIdeal_one,mem_localResidueIdeal] at hx
  exact hx

theorem five_rank_obstruction (x : Fin 50 → O)
    (hn : pfaffianDiscriminant x ≠ 0) (ho : localNatOrder v (pfaffianDiscriminant x) ≤ 1)
    (h : ∀ r : Fin 5, 2 ≤ r → ∀ i, φ (pfaffianCoordinateMatrices x r i 2) = 0) : False := by
  let p : Fin 5 → ℤ := ![1,1,0,0,0]
  let q : Fin 5 → ℤ := ![0,0,-1,0,0]
  have he : fiveEntryBound v ((O).subtype ∘ x) p q := by
    intro r i j
    rw [show pfaffianCoordinateMatrices ((O).subtype ∘ x) r = _ from
      pfaffianCoordinateMatrices_map x (O).subtype r,Matrix.map_apply]
    by_cases h₀ : i = j
    · subst j
      have hz : pfaffianCoordinateMatrices x r i i = 0 := by
        fin_cases i <;> rfl
      rw [hz,map_zero,map_zero]
      exact zero_le
    by_cases h₁ : 0 ≤ p r + q i + q j
    · exact (pfaffianCoordinateMatrices x r i j).property.trans (by
        rw [←WithZero.exp_zero,WithZero.exp_le_exp]; exact h₁)
    have h₂ : 2 ≤ r ∧ (i = 2 ∨ j = 2) ∧ p r + q i + q j = -1 := by
      have hi : q i = if i = 2 then -1 else 0 := by fin_cases i <;> rfl
      have hj : q j = if j = 2 then -1 else 0 := by fin_cases j <;> rfl
      have hr : p r = if 2 ≤ r then 0 else 1 := by fin_cases r <;> rfl
      rw [hi,hj,hr] at h₁ ⊢
      split_ifs at h₁ ⊢ <;> grind
    rw [h₂.2.2]
    apply five_residue_bound
    rcases h₂.2.1 with rfl|rfl
    · rw [show pfaffianCoordinateMatrices x r 2 j = -pfaffianCoordinateMatrices x r j 2 from
        congrArg (fun M : Matrix (Fin 5) (Fin 5) O => M j 2) (pfaffianCoordinateMatrices_skew x r),
        map_neg,h r h₂.1,neg_zero]
    · exact h r h₂.1 i
  have hf := five_slope v x p q he (by norm_num [Fin.sum_univ_five,p,q]) hn ho 1
  norm_num [Fin.sum_univ_five,p,q] at hf


theorem five_residue_transform (h₂ : (2:k) ≠ 0) (x : Fin 50 → O)
    (G H : Matrix (Fin 5) (Fin 5) O) (r : Fin 5) :
    (pfaffianCoordinateMatrices (pfaffianActionMatrix G H *ᵥ x) r).map φ =
      (H.map φ).transpose *
        pfaffianEvaluation (pfaffianCoordinateModel (φ ∘ x)) ((G.map φ).col r) * H.map φ := by
  rw [←pfaffianCoordinateMatrices_map]
  have he : φ ∘ (pfaffianActionMatrix G H *ᵥ x) =
      pfaffianVectorTransform (φ ∘ x) (G.map φ) (H.map φ) := by
    rw [←pfaffianActionMatrix_field,←pfaffianActionMatrix_map]
    exact funext (RingHom.map_mulVec φ (pfaffianActionMatrix G H) x)
  rw [show (fun i => φ ((pfaffianActionMatrix G H *ᵥ x) i)) = _ from he,
    pfaffianVectorTransform_tensor_two_ne_zero h₂]
  rfl

theorem five_rank_change (hInv : FisherPfaffianRelativeInvariantInput)
    (h₂ : (2:k) ≠ 0) (x : Fin 50 → O)
    (hn : pfaffianDiscriminant x ≠ 0) (ho : localNatOrder v (pfaffianDiscriminant x) ≤ 1)
    (G H : Matrix (Fin 5) (Fin 5) k) (hg : G.det ≠ 0) (hh : H.det ≠ 0)
    (h : ∀ r : Fin 5, 2 ≤ r →
      pfaffianEvaluation (pfaffianCoordinateModel (φ ∘ x)) (G.col r) *ᵥ H.col 2 = 0) : False := by
  obtain ⟨A,ha⟩ := QuadricIntegralChart.gl_lift φ (QuadricIntegralLift.residue_unit v)
    IsLocalRing.residue_surjective 5 (GeneralLinearGroup.mk'' G (isUnit_iff_ne_zero.mpr hg))
  obtain ⟨B,hb⟩ := QuadricIntegralChart.gl_lift φ (QuadricIntegralLift.residue_unit v)
    IsLocalRing.residue_surjective 5 (GeneralLinearGroup.mk'' H (isUnit_iff_ne_zero.mpr hh))
  let y := pfaffianActionMatrix A.val B.val *ᵥ x
  let : CharZero O := ⟨fun m n e => CharZero.cast_injective (R:=F) (by
    simpa only [map_natCast] using congrArg (O).subtype e)⟩
  have hA := (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  have hB := (Matrix.isUnit_iff_isUnit_det _).mp B.isUnit
  have hd : pfaffianDiscriminant y =
      (A.val.det * B.val.det ^ 2) ^ 12 * pfaffianDiscriminant x :=
    pfaffianActionMatrix_charZero_relative hInv x A.val B.val hA.ne_zero hB.ne_zero
  have hu : IsUnit ((A.val.det * B.val.det ^ 2) ^ 12) :=
    (hA.mul (hB.pow _)).pow _
  have hy : pfaffianDiscriminant y ≠ 0 := hd.symm ▸ mul_ne_zero hu.ne_zero hn
  have ho' : localNatOrder v (pfaffianDiscriminant y) ≤ 1 := by
    rw [hd,localNatOrder_mul_of_ne_zero v _ _ hu.ne_zero hn]
    have hz : localNatOrder v ((A.val.det * B.val.det ^ 2) ^ 12) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hp
      have he := (localResidueIdeal_iff v 1 ((A.val.det * B.val.det ^ 2) ^ 12)).mpr (Or.inr hp)
      rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff] at he
      exact (hu.map φ).ne_zero he
    rw [hz,zero_add]
    exact ho
  apply five_rank_obstruction v y hy ho'
  intro r hr i
  change ((pfaffianCoordinateMatrices (pfaffianActionMatrix A.val B.val *ᵥ x) r).map φ) i 2 = 0
  rw [five_residue_transform v h₂,show A.val.map φ = G from congrArg (fun z : GL (Fin 5) k => z.val) ha,
    show B.val.map φ = H from congrArg (fun z : GL (Fin 5) k => z.val) hb,Matrix.mul_assoc]
  change (H.transpose *ᵥ (pfaffianEvaluation _ (G.col r) *ᵥ H.col 2)) i = 0
  rw [h r hr,mulVec_zero]
  rfl


theorem five_residue_rank (hInv : FisherPfaffianRelativeInvariantInput)
    (h₂ : (2:k) ≠ 0) (x : Fin 50 → O)
    (hn : pfaffianDiscriminant x ≠ 0) (ho : localNatOrder v (pfaffianDiscriminant x) ≤ 1)
    (z : Fin 5 → k) (hz : z ≠ 0) (l m : (Fin 5 → k) →ₗ[k] k)
    (h : ∀ t, l t = 0 → m t = 0 →
      pfaffianEvaluation (pfaffianCoordinateModel (φ ∘ x)) t *ᵥ z = 0) : False := by
  let f : Fin 2 → (Fin 5 → k) →ₗ[k] k := ![l,m]
  let U := LinearMap.ker (LinearMap.pi f)
  have hu : 3 ≤ finrank k U := pfaffianLinearKernel_finrank 2 f
  obtain ⟨a,ha⟩ := exists_linearIndependent_of_le_finrank hu
  have hb := ha.map' U.subtype (Submodule.ker_subtype U)
  obtain ⟨d,hd⟩ := exists_linearIndependent_cons_of_lt_finrank hb (show 3 < finrank k (Fin 5 → k) by simp)
  obtain ⟨e,he⟩ := exists_linearIndependent_cons_of_lt_finrank hd (show 4 < finrank k (Fin 5 → k) by simp)
  let w : Fin 5 → Fin 5 → k := Fin.cons e (Fin.cons d (U.subtype ∘ a))
  let G : Matrix (Fin 5) (Fin 5) k := Matrix.of fun i j => w j i
  have hG : LinearIndependent k G.col := he
  obtain ⟨H,hH,hz',_⟩ := HigherSiegel.pfaffian_kernel_axes ⊤ (by simp) z hz (Submodule.mem_top)
  apply five_rank_change v hInv h₂ x hn ho G H
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det G).mp
      (Matrix.linearIndependent_col_iff_isUnit.mp hG))) hH
  intro r hr
  rw [hz']
  have hx : G.col r ∈ U := by
    fin_cases r
    · contradiction
    · contradiction
    · exact (a 0).property
    · exact (a 1).property
    · exact (a 2).property
  have h' := (pfaffianLinearKernel_iff 2 f _).mp hx
  exact h _ (h' 0) (h' 1)


theorem five_rank_reindex (hInv : FisherPfaffianRelativeInvariantInput)
    (h₂ : (2:k) ≠ 0) (x : Fin 50 → O)
    (hn : pfaffianDiscriminant x ≠ 0) (ho : localNatOrder v (pfaffianDiscriminant x) ≤ 1)
    (σ : Equiv.Perm (Fin 5)) (z : Fin 5 → k) (hz : z ≠ 0) (l m : (Fin 5 → k) →ₗ[k] k)
    (h : ∀ t, l t = 0 → m t = 0 →
      (∑ r, t r • (pfaffianCoordinateMatrices (φ ∘ x) (σ r)).submatrix σ σ) *ᵥ z = 0) : False := by
  let f : (Fin 5 → k) →ₗ[k] (Fin 5 → k) :=
    { toFun := fun t => t ∘ σ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hz' : z ∘ σ.symm ≠ 0 := by
    intro he
    apply hz
    funext j
    simpa using congrFun he (σ j)
  apply five_residue_rank v hInv h₂ x hn ho (z ∘ σ.symm) hz' (l.comp f) (m.comp f)
  intro t ht hu
  have e := h (t ∘ σ) ht hu
  let M := pfaffianEvaluation (pfaffianCoordinateModel (φ ∘ x)) t
  have he : M.submatrix σ σ =
      ∑ r, (t ∘ σ) r • (pfaffianCoordinateMatrices (φ ∘ x) (σ r)).submatrix σ σ := by
    ext i j
    simp only [M,pfaffianEvaluation,pfaffianCoordinateModel,submatrix_apply,Matrix.sum_apply,
      Matrix.smul_apply,Function.comp_apply]
    exact (Equiv.sum_comp σ (fun r => t r • pfaffianCoordinateMatrices (φ ∘ x) r (σ i) (σ j))).symm
  rw [←he,submatrix_mulVec_equiv] at e
  exact funext fun j => by simpa using congrFun e (σ.symm j)

end SelmerRank.HigherRecord
