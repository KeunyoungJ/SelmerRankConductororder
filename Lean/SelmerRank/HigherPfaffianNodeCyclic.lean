import SelmerRank.HigherPfaffianNodeDet

/-! A cyclic placement of the lower pivot gives the signed equations at the candidate smooth point. -/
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

def nodeCycle (i : Fin 3) : S :=
  Equiv.ofBijective (![Fin.natAdd 2 (i+1), Fin.natAdd 2 (i+2),0,1,Fin.natAdd 2 i] : N → N)
    (by fin_cases i <;> decide)

def nodeCyclic (i : Fin 3) (A : M) := A.submatrix (nodeCycle i) (nodeCycle i)

theorem node_cyclic_values (i : Fin 3) (A : M) (hs : A.transpose = -A) :
    let B := nodeCyclic i A
    let z := nodeLower A
    let u := nodeTop A
    let v := nodeBottom A
    B 0 1 = z i ∧ signedVector B 4 = z i * A 0 1 -
      u (i+1) * v (i+2) + u (i+2) * v (i+1) ∧
      signedVector B 3 = -(u ⬝ᵥ z) ∧ signedVector B 2 = v ⬝ᵥ z := by
  intro B z u v
  have h (j k : N) : A k j = -A j k := congrArg (fun Z => Z j k) hs
  fin_cases i <;>
    norm_num [B,z,u,v,nodeCyclic,nodeCycle,nodeLower,nodeTop,nodeBottom,signedVector,
      Fin.succAbove,Matrix.submatrix_apply,vec3_dotProduct,h 2 3,h 2 4,h 3 4,
      h 0 2,h 0 3,h 0 4,h 1 2,h 1 3,h 1 4] <;> exact ⟨by ring,by ring,by ring⟩


theorem node_cyclic_polar (i : Fin 3) (A B : M) (ha : A.transpose = -A)
    (hb : B.transpose = -B) (h : nodeLower B = 0) :
    let p := polarVector (nodeCyclic i A) (nodeCyclic i B)
    p 3 = -(nodeTop B ⬝ᵥ nodeLower A) ∧ p 2 = nodeBottom B ⬝ᵥ nodeLower A := by
  intro p
  have hs : (A+B).transpose = -(A+B) := by rw [transpose_add,ha,hb,neg_add]
  have h₁ := node_cyclic_values i (A+B) hs
  have h₂ := node_cyclic_values i A ha
  have h₃ := node_cyclic_values i B hb
  have hz : nodeLower (A+B) = nodeLower A + nodeLower B := by
    funext j
    fin_cases j <;> simp [nodeLower,add_comm]
  have ht : nodeTop (A+B) = nodeTop A + nodeTop B := by
    funext j
    fin_cases j <;> rfl
  have hu : nodeBottom (A+B) = nodeBottom A + nodeBottom B := by
    funext j
    fin_cases j <;> rfl
  have he : nodeCyclic i A + nodeCyclic i B = nodeCyclic i (A+B) := rfl
  unfold p polarVector
  rw [he]
  constructor
  · rw [Pi.sub_apply,Pi.sub_apply,h₁.2.2.1,h₂.2.2.1,h₃.2.2.1,hz,ht,h,add_zero,add_dotProduct,dotProduct_zero]
    ring
  · rw [Pi.sub_apply,Pi.sub_apply,h₁.2.2.2,h₂.2.2.2,h₃.2.2.2,hz,hu,h,add_zero,add_dotProduct,dotProduct_zero]
    ring


theorem node_cyclic_pivot (i : Fin 3) (A : M) (ha : A.transpose = -A) (a : F) :
    let p := polarVector (nodeCyclic i A) (nodeCyclic i (pivotMatrix a))
    p 4 = nodeLower A i * a ∧ p 3 = 0 ∧ p 2 = 0 := by
  intro p
  have hb : (pivotMatrix a).transpose = -pivotMatrix a := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [pivotMatrix]
  have hz : nodeLower (pivotMatrix a) = 0 := by funext j; fin_cases j <;> simp [nodeLower,pivotMatrix]
  have h := node_cyclic_polar i A (pivotMatrix a) ha hb hz
  have hs : (A + pivotMatrix a).transpose = -(A + pivotMatrix a) := by rw [transpose_add,ha,hb,neg_add]
  have h₁ := node_cyclic_values i (A + pivotMatrix a) hs
  have h₂ := node_cyclic_values i A ha
  have h₃ := node_cyclic_values i (pivotMatrix a) hb
  have he : nodeCyclic i A + nodeCyclic i (pivotMatrix a) = nodeCyclic i (A + pivotMatrix a) := rfl
  have hA : nodeLower (A + pivotMatrix a) = nodeLower A := by
    funext j; fin_cases j <;> simp [nodeLower,pivotMatrix]
  have hB : nodeTop (A + pivotMatrix a) = nodeTop A := by
    funext j; fin_cases j <;> simp [nodeTop,pivotMatrix]
  have hC : nodeBottom (A + pivotMatrix a) = nodeBottom A := by
    funext j; fin_cases j <;> simp [nodeBottom,pivotMatrix]
  constructor
  · unfold p polarVector
    rw [he,Pi.sub_apply,Pi.sub_apply,h₁.2.1,h₂.2.1,h₃.2.1,hA,hB,hC,hz]
    simp [nodeTop,nodeBottom,pivotMatrix]
    ring
  · have ht : nodeTop (pivotMatrix a) = 0 := by funext j; fin_cases j <;> rfl
    have hb' : nodeBottom (pivotMatrix a) = 0 := by funext j; fin_cases j <;> rfl
    rw [ht,hb',zero_dotProduct,neg_zero] at h
    exact h


theorem node_cyclic_lift (x : Fin 50 → F) (i : Fin 3) (a : F) (ha : a ≠ 0)
    (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a) (b c d : F)
    (hz : nodeLower (nodeLine x b c d) i ≠ 0)
    (ht : nodeTop (nodeLine x b c d) ⬝ᵥ nodeLower (nodeLine x b c d) = 0)
    (hu : nodeBottom (nodeLine x b c d) ⬝ᵥ nodeLower (nodeLine x b c d) = 0) :
    ∃ t : F, let A := pfaffianForm x ![t,1,b,c,d]
      nodeLower A = nodeLower (nodeLine x b c d) ∧
      signedVector (nodeCyclic i A) 4 = 0 ∧ signedVector (nodeCyclic i A) 3 = 0 ∧
      signedVector (nodeCyclic i A) 2 = 0 := by
  let B := nodeLine x b c d
  let Z := nodeLower B
  let q := signedVector (nodeCyclic i B) 4
  let t := -q / (Z i * a)
  let A := pfaffianForm x ![t,1,b,c,d]
  have h : A = B + t • pivotMatrix a := by
    rw [←hM]
    ext j k
    simp [A,B,nodeLine,pfaffianForm,pfaffianEvaluation,pfaffianCoordinateModel,Fin.sum_univ_five]
    ring
  have hl : nodeLower A = Z := by
    rw [h]
    funext j
    fin_cases j <;> simp [nodeLower,pivotMatrix,Z]
  have h₁ : nodeTop A = nodeTop B := by
    rw [h]
    funext j
    fin_cases j <;> simp [nodeTop,pivotMatrix]
  have h₂ : nodeBottom A = nodeBottom B := by
    rw [h]
    funext j
    fin_cases j <;> simp [nodeBottom,pivotMatrix]
  have he := node_cyclic_values i A (coordinate_skew x ![t,1,b,c,d])
  refine ⟨t,hl,?_,?_,?_⟩
  · rw [he.2.1,hl,h₁,h₂,show A 0 1 = B 0 1 + t * a by rw [h]; rfl]
    have hq := (node_cyclic_values i B (coordinate_skew x ![0,1,b,c,d])).2.1
    change q = _ at hq
    have htz : t * (Z i * a) = -q := div_mul_cancel₀ _ (mul_ne_zero hz ha)
    linear_combination htz - hq
  · rw [he.2.2.1,hl,h₁]
    exact neg_eq_zero.mpr ht
  · rw [he.2.2.2,hl,h₂]
    exact hu


def nodeColumnChange (t b c d : F) : M :=
  !![t,1,0,0,0;1,0,0,0,0;b,0,1,0,0;c,0,0,1,0;d,0,0,0,1]

theorem node_column_change_det (t b c d : F) : (nodeColumnChange t b c d).det ≠ 0 := by
  let A := (1 : M).updateCol 1 ![t,1,b,c,d]
  have hd : A.det = 1 := by
    rw [show A = (1 : M).updateCol 1 ![t,1,b,c,d] from rfl,← cramer_apply,cramer_one]
    rfl
  have he : nodeColumnChange t b c d = A.submatrix id (Equiv.swap 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [nodeColumnChange,A,Matrix.updateCol,Equiv.swap_apply_def]
  rw [he,det_permute',hd,mul_one]
  exact (Units.isUnit _ |>.map (Int.castRingHom F)).ne_zero

theorem node_cyclic_transform (x : Fin 50 → F) (h₂ : (2:F) ≠ 0) (i : Fin 3) (G : M) (r : N) :
    pfaffianCoordinateMatrices
      (pfaffianVectorTransform x G (Equiv.Perm.permMatrix (R:=F) (nodeCycle i).symm)) r =
      nodeCyclic i (pfaffianForm x (G.col r)) := by
  rw [← coordinate_eval,residue_form_transform h₂,mulVec_single_one]
  ext j k
  rw [pivot_permutation,Equiv.symm_symm]
  rfl


theorem node_cyclic_jacobian (x : Fin 50 → F) (h₂ : (2:F) ≠ 0) (i : Fin 3)
    (a : F) (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a)
    (h₃ : pivotRow x 3 = 0) (h₄ : pivotRow x 4 = 0) (t b c d : F)
    (hz : nodeLower (pfaffianForm x ![t,1,b,c,d]) = nodeZ x b) :
    let G := nodeColumnChange t b c d
    let H := Equiv.Perm.permMatrix (R:=F) (nodeCycle i).symm
    let y := pfaffianVectorTransform x G H
    (pfJacobian y ![1,3,4]).det = -(nodeZ x b i * a * (nodePencil x b).det) := by
  intro G H y
  let A := pfaffianForm x ![t,1,b,c,d]
  have hs : A.transpose = -A := coordinate_skew x _
  have h₀ : pfaffianCoordinateMatrices y 0 = nodeCyclic i A := node_cyclic_transform x h₂ i G 0
  have h₁ : pfaffianCoordinateMatrices y 1 = nodeCyclic i (pivotMatrix a) := by
    rw [show pfaffianCoordinateMatrices y 1 = _ from node_cyclic_transform x h₂ i G 1,
      show G.col 1 = Pi.single 0 1 by funext j; fin_cases j <;> simp [G,nodeColumnChange],
      coordinate_eval,hM]
  have ht (r : N) (hr : r = 3 ∨ r = 4) : pfaffianCoordinateMatrices y r =
      nodeCyclic i (pfaffianCoordinateMatrices x r) := by
    rw [show pfaffianCoordinateMatrices y r = _ from node_cyclic_transform x h₂ i G r,
      show G.col r = Pi.single r 1 by
        rcases hr with rfl|rfl <;> funext j <;> fin_cases j <;> simp [G,nodeColumnChange],
      coordinate_eval]
  have he (r : N) : nodeDerivative y r 0 =
      polarVector (nodeCyclic i A) (pfaffianCoordinateMatrices y r) := by
    rw [node_derivative_polar,h₀]
  have h := node_cyclic_pivot i A hs a
  have h' (r : N) (hl : pivotRow x r = 0) :=
    node_cyclic_polar i A (pfaffianCoordinateMatrices x r) hs
      (pfaffianCoordinateMatrices_skew x r) (node_lower_zero x r hl)
  have hp : (pfJacobian y ![1,3,4]).det =
      nodeDerivative y 1 0 4 *
        (nodeDerivative y 3 0 3 * nodeDerivative y 4 0 2 -
        nodeDerivative y 4 0 3 * nodeDerivative y 3 0 2) -
      nodeDerivative y 3 0 4 *
        (nodeDerivative y 1 0 3 * nodeDerivative y 4 0 2 -
        nodeDerivative y 4 0 3 * nodeDerivative y 1 0 2) +
      nodeDerivative y 4 0 4 *
        (nodeDerivative y 1 0 3 * nodeDerivative y 3 0 2 -
        nodeDerivative y 3 0 3 * nodeDerivative y 1 0 2) := by
    rw [Matrix.det_fin_three]
    unfold pfJacobian nodeDerivative
    simp
    ring
  rw [hp,he,he,he,h₁,ht 3 (.inl rfl),ht 4 (.inr rfl),h.1,h.2.1,h.2.2,
    (h' 3 h₃).1,(h' 3 h₃).2,
    (h' 4 h₄).1,(h' 4 h₄).2,show nodeLower A = _ from hz]
  simp [nodePencil,Matrix.det_fin_two]
  ring


def NodeSmooth (x : Fin 50 → F) : Prop :=
  ∃ G H : M, G.det ≠ 0 ∧ H.det ≠ 0 ∧
    let y := pfaffianVectorTransform x G H
    pfaffianCoordinateMatrices y 0 0 1 ≠ 0 ∧
      (∀ j : Fin 3, pfaffianOrderedCoefficient y ((![4,3,2] : Fin 3 → N) j) 0 0 = 0) ∧
      (pfJacobian y ![1,3,4]).det ≠ 0

theorem node_smooth_frame (x : Fin 50 → F) (h₂ : (2:F) ≠ 0)
    (hm : NodeMarked x) (hs : NodeSimple x) (a : F) (ha : a ≠ 0)
    (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a)
    (h₃ : pivotRow x 3 = 0) (h₄ : pivotRow x 4 = 0) : NodeSmooth x := by
  obtain ⟨b,hb,hz⟩ := node_pencil_direction x h₂ (node_block_det x hm hs a hM h₃ h₄)
  obtain ⟨c,d,hc,hd⟩ := node_line_solve x b hb
  have he := node_line_lower x h₃ h₄ b c d
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have hi' : nodeLower (nodeLine x b c d) i ≠ 0 := by rw [he]; exact hi
  obtain ⟨t,ht,ht₄,ht₃,ht₂⟩ := node_cyclic_lift x i a ha hM b c d hi'
    (by rw [he]; exact hc) (by rw [he]; exact hd)
  let G := nodeColumnChange t b c d
  let H := Equiv.Perm.permMatrix (R:=F) (nodeCycle i).symm
  let y := pfaffianVectorTransform x G H
  have hy : pfaffianCoordinateMatrices y 0 = nodeCyclic i (pfaffianForm x ![t,1,b,c,d]) :=
    node_cyclic_transform x h₂ i G 0
  refine ⟨G,H,node_column_change_det _ _ _ _,?_,?_,?_,?_⟩
  · unfold H
    rw [det_permutation]
    exact (Units.isUnit _ |>.map (Int.castRingHom F)).ne_zero
  · rw [hy,(node_cyclic_values i _ (coordinate_skew x _)).1,ht]
    exact hi'
  · intro j
    have hv (r : N) : pfaffianOrderedCoefficient y r 0 0 =
        signedVector (pfaffianCoordinateMatrices y 0) r := rfl
    rw [hv,hy]
    fin_cases j
    · exact ht₄
    · exact ht₃
    · exact ht₂
  · have hj := node_cyclic_jacobian x h₂ i a hM h₃ h₄ t b c d (ht.trans he)
    rw [hj]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hi ha) hb)

theorem node_smooth_of_marked (x : Fin 50 → F) (h₂ : (2:F) ≠ 0)
    (hm : NodeMarked x) (hs : NodeSimple x) (hn : pfaffianCoordinateMatrices x 0 ≠ 0) :
    NodeSmooth x := by
  obtain ⟨G,H,a,hG,hH,ha,hm',hs',hM,h₃,h₄⟩ := node_pivot_frame h₂ x hm hs hn
  obtain ⟨U,V,hU,hV,he⟩ := node_smooth_frame _ h₂ hm' hs' a ha hM h₃ h₄
  refine ⟨G*U,H*V,by rw [det_mul]; exact mul_ne_zero hG hU,by rw [det_mul]; exact mul_ne_zero hH hV,?_⟩
  rw [← pfaffianVectorTransform_mul_two_ne_zero h₂]
  exact he

end SelmerRank.HigherRecord
