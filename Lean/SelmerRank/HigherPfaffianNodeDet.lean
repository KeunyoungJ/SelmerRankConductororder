import SelmerRank.HigherPfaffianNodeBlock

/-! The mixed block is nonsingular and yields one of three residue directions with nonzero pencil determinant. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

theorem node_kernel_axis (A : Matrix (Fin 15) (Fin 15) F) (h : A.adjugate ≠ 0)
    (h₀ : A.col 0 = 0) (u : Fin 15 → F) (hu : A *ᵥ u = 0) (hz : u 0 = 0) : u = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hi
  have e : A *ᵥ Pi.single 0 1 = 0 := by rw [mulVec_single_one]; exact h₀
  have h' := node_adj_relation A _ e 0 i k
  rw [Pi.single_eq_same,one_mul] at h'
  have hh : A.adjugate 0 k ≠ 0 := by
    intro hn
    rw [hn,mul_zero] at h'
    exact hk h'
  funext j
  have hj := node_adj_relation A u hu j 0 k
  rw [hz,zero_mul] at hj
  exact (mul_eq_zero.mp hj).resolve_right hh

def nodeBlock (x : Fin 50 → F) : Matrix (Fin 2) (Fin 2) F :=
  !![nodePair x 4 3 + nodePair x 3 4, nodePair x 4 4 + nodePair x 4 4;
    -(nodePair x 3 3 + nodePair x 3 3), -(nodePair x 3 4 + nodePair x 4 3)]


theorem node_block_injective (x : Fin 50 → F) (hm : NodeMarked x) (hs : NodeSimple x)
    (a : F) (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a)
    (h₃ : pivotRow x 3 = 0) (h₄ : pivotRow x 4 = 0) (t : Fin 2 → F)
    (ht : nodeBlock x *ᵥ t = 0) : t = 0 := by
  let u : Fin 15 → F := t 0 • Pi.single 3 1 + t 1 • Pi.single 4 1
  have hu : pfaffianDiscriminantMatrix x *ᵥ u = 0 := by
    unfold u
    rw [mulVec_add,mulVec_smul,mulVec_smul,mulVec_single_one,mulVec_single_one]
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.col,transpose_apply,Pi.zero_apply]
    rw [show pfaffianDiscriminantMatrix x i 3 = _ from node_mixed_column x a hM h₃ h₄ 3 (Or.inl rfl) i,
      show pfaffianDiscriminantMatrix x i 4 = _ from node_mixed_column x a hM h₃ h₄ 4 (Or.inr rfl) i]
    have b₀ := congrFun ht 0
    have b₁ := congrFun ht 1
    simp [mulVec,dotProduct,Fin.sum_univ_two,nodeBlock] at b₀ b₁
    split_ifs
    · linear_combination a*b₀
    · linear_combination a*b₁
    · simp
  have hz := node_kernel_axis _ (node_simple_adj x hs) ((node_marked_iff x).mp hm) u hu (by simp [u])
  funext i
  fin_cases i
  · simpa [u] using congrFun hz 3
  · simpa [u] using congrFun hz 4

theorem node_block_det (x : Fin 50 → F) (hm : NodeMarked x) (hs : NodeSimple x)
    (a : F) (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a)
    (h₃ : pivotRow x 3 = 0) (h₄ : pivotRow x 4 = 0) : (nodeBlock x).det ≠ 0 := by
  intro e
  obtain ⟨t,hn,ht⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
  exact hn (node_block_injective x hm hs a hM h₃ h₄ t ht)


def nodeZ (x : Fin 50 → F) (b : F) :=
  nodeLower (pfaffianCoordinateMatrices x 1) + b • nodeLower (pfaffianCoordinateMatrices x 2)

def nodePencil (x : Fin 50 → F) (b : F) : Matrix (Fin 2) (Fin 2) F :=
  !![nodeTop (pfaffianCoordinateMatrices x 3) ⬝ᵥ nodeZ x b,
    nodeTop (pfaffianCoordinateMatrices x 4) ⬝ᵥ nodeZ x b;
    nodeBottom (pfaffianCoordinateMatrices x 3) ⬝ᵥ nodeZ x b,
    nodeBottom (pfaffianCoordinateMatrices x 4) ⬝ᵥ nodeZ x b]

theorem node_pencil_identity (x : Fin 50 → F) :
    ((nodePencil x 1).det - (nodePencil x (-1)).det)^2 -
      8 * (nodePencil x 0).det * ((nodePencil x 1).det + (nodePencil x (-1)).det -
        2 * (nodePencil x 0).det) = -4 * (nodeBlock x).det := by
  simp [nodePencil,nodeBlock,nodePair,nodeZ,Matrix.det_fin_two,dotProduct_add]
  ring

theorem node_pencil_direction (x : Fin 50 → F) (h₂ : (2:F) ≠ 0) (hd : (nodeBlock x).det ≠ 0) :
    ∃ b : F, (nodePencil x b).det ≠ 0 ∧ nodeZ x b ≠ 0 := by
  have ht : ∃ b : F, (nodePencil x b).det ≠ 0 := by
    by_contra! h
    have he := node_pencil_identity x
    rw [h 0,h 1,h (-1)] at he
    have h₄ : (4:F) ≠ 0 := by rw [show (4:F) = 2^2 by norm_num]; exact pow_ne_zero _ h₂
    exact mul_ne_zero (neg_ne_zero.mpr h₄) hd (by simpa using he.symm)
  obtain ⟨b,hb⟩ := ht
  refine ⟨b,hb,fun hz => hb ?_⟩
  simp [nodePencil,hz,Matrix.det_fin_two]


def nodeLine (x : Fin 50 → F) (b c d : F) : M :=
  pfaffianForm x ![0,1,b,c,d]

theorem node_line_lower (x : Fin 50 → F) (h₃ : pivotRow x 3 = 0) (h₄ : pivotRow x 4 = 0)
    (b c d : F) : nodeLower (nodeLine x b c d) = nodeZ x b := by
  have hu (j : N) (h : pivotRow x j = 0) :=
    node_lower_zero x j h
  have h3 := hu 3 h₃
  have h4 := hu 4 h₄
  have he (i j : N) : nodeLine x b c d i j =
      pfaffianCoordinateMatrices x 1 i j + b * pfaffianCoordinateMatrices x 2 i j +
        c * pfaffianCoordinateMatrices x 3 i j + d * pfaffianCoordinateMatrices x 4 i j := by
    simp [nodeLine,pfaffianForm,pfaffianEvaluation,pfaffianCoordinateModel,Fin.sum_univ_five]
  funext i
  fin_cases i <;> simp [nodeLower,he,nodeZ,show pfaffianCoordinateMatrices x 3 3 4 = 0 from congrFun h3 0,
    show pfaffianCoordinateMatrices x 4 3 4 = 0 from congrFun h4 0,
    show pfaffianCoordinateMatrices x 3 2 3 = 0 from congrFun h3 2,
    show pfaffianCoordinateMatrices x 4 2 3 = 0 from congrFun h4 2,
    show pfaffianCoordinateMatrices x 3 2 4 = 0 from neg_eq_zero.mp (congrFun h3 1),
    show pfaffianCoordinateMatrices x 4 2 4 = 0 from neg_eq_zero.mp (congrFun h4 1)]
  exact add_comm _ _


theorem node_line_solve (x : Fin 50 → F) (b : F) (hb : (nodePencil x b).det ≠ 0) :
    ∃ c d : F, nodeTop (nodeLine x b c d) ⬝ᵥ nodeZ x b = 0 ∧
      nodeBottom (nodeLine x b c d) ⬝ᵥ nodeZ x b = 0 := by
  let z := nodeZ x b
  let A := fun i => nodeTop (pfaffianCoordinateMatrices x i)
  let B := fun i => nodeBottom (pfaffianCoordinateMatrices x i)
  let v := ![-((A 1 + b • A 2) ⬝ᵥ z),-((B 1 + b • B 2) ⬝ᵥ z)]
  let w := (nodePencil x b)⁻¹ *ᵥ v
  have he : nodePencil x b *ᵥ w = v := by
    unfold w
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb),one_mulVec]
  have ha : nodeTop (nodeLine x b (w 0) (w 1)) =
      A 1 + b • A 2 + w 0 • A 3 + w 1 • A 4 := by
    funext i
    fin_cases i <;> simp [A,nodeTop,nodeLine,pfaffianForm,pfaffianEvaluation,
      pfaffianCoordinateModel,Fin.sum_univ_five]
  have hc : nodeBottom (nodeLine x b (w 0) (w 1)) =
      B 1 + b • B 2 + w 0 • B 3 + w 1 • B 4 := by
    funext i
    fin_cases i <;> simp [B,nodeBottom,nodeLine,pfaffianForm,pfaffianEvaluation,
      pfaffianCoordinateModel,Fin.sum_univ_five]
  refine ⟨w 0,w 1,?_,?_⟩
  · rw [ha]
    have h := congrFun he 0
    rw [mulVec,dotProduct,Fin.sum_univ_two] at h
    change (A 3 ⬝ᵥ z) * w 0 + (A 4 ⬝ᵥ z) * w 1 = -((A 1 + b • A 2) ⬝ᵥ z) at h
    rw [add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct]
    change ((A 1 + b • A 2) ⬝ᵥ z) + w 0 • (A 3 ⬝ᵥ z) + w 1 • (A 4 ⬝ᵥ z) = 0
    rw [smul_eq_mul,smul_eq_mul]
    linear_combination h
  · rw [hc]
    have h := congrFun he 1
    rw [mulVec,dotProduct,Fin.sum_univ_two] at h
    change (B 3 ⬝ᵥ z) * w 0 + (B 4 ⬝ᵥ z) * w 1 = -((B 1 + b • B 2) ⬝ᵥ z) at h
    rw [add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct]
    change ((B 1 + b • B 2) ⬝ᵥ z) + w 0 • (B 3 ⬝ᵥ z) + w 1 • (B 4 ⬝ᵥ z) = 0
    rw [smul_eq_mul,smul_eq_mul]
    linear_combination h

end SelmerRank.HigherRecord
