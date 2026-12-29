import SelmerRank.HigherPfaffianNodeSimple
import SelmerRank.HigherFiveResidue

/-! Put the first alternating matrix of a marked residue model into pivot form, without a characteristic-zero assumption. -/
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

theorem node_marked_iff (x : Fin 50 → F) :
    NodeMarked x ↔ (pfaffianDiscriminantMatrix x).col 0 = 0 := by
  have he : quadraticVec (Pi.single 0 (1:F)) = Pi.single 0 1 := by
    funext i
    fin_cases i <;> simp [quadraticVec,pfaffianQuadraticMonomial]
  rw [NodeMarked,he,mulVec_single_one]

theorem node_pivot_entry (x : Fin 50 → F) (hm : NodeMarked x) (r : N) :
    pfaffianOrderedCoefficient x r 0 0 = 0 := by
  have h := congrFun ((node_marked_iff x).mp hm) (Fin.castAdd 10 r)
  change pfaffianDiscriminantMatrix x (Fin.castAdd 10 r) 0 = 0 at h
  rw [pfaffianDiscriminantMatrix,dite_eq_left (show (Fin.castAdd 10 r).val < 5 from r.isLt)] at h
  simpa [orderedQuadraticCoeff,pfaffianQuadraticMonomial] using h

theorem node_pivot_relation (x : Fin 50 → F) (hm : NodeMarked x) (i j : N) :
    let A := pfaffianCoordinateMatrices x 0
    A 0 1 * A i j = A 0 i * A 1 j - A 0 j * A 1 i := by
  intro A
  have hs (b c : N) : A c b = -A b c := congrArg (fun Z => Z b c) (pfaffianCoordinateMatrices_skew x 0)
  have hd (b : N) : A b b = 0 := by fin_cases b <;> rfl
  have h₂ := node_pivot_entry x hm 2
  have h₃ := node_pivot_entry x hm 3
  have h₄ := node_pivot_entry x hm 4
  norm_num [pfaffianOrderedCoefficient,Fin.succAbove] at h₂ h₃ h₄
  change A 0 1*A 3 4 - A 0 3*A 1 4 + A 0 4*A 1 3 = 0 at h₂
  change -(A 0 4*A 1 2)+(A 0 2*A 1 4 - A 0 1*A 2 4) = 0 at h₃
  change A 0 1*A 2 3 - A 0 2*A 1 3 + A 0 3*A 1 2 = 0 at h₄
  fin_cases i <;> fin_cases j <;> norm_num [hd,hs 0 1,hs 0 2,hs 1 2,hs 0 3,hs 1 3,hs 0 4,hs 1 4,hs 2 3,hs 2 4,hs 3 4] <;>
    first | solve | ring
          | solve | linear_combination h₂
          | solve | linear_combination -h₂
          | solve | linear_combination h₃
          | solve | linear_combination -h₃
          | solve | linear_combination h₄
          | solve | linear_combination -h₄


theorem node_pivot_matrix (x : Fin 50 → F) (hm : NodeMarked x)
    (ha : pfaffianCoordinateMatrices x 0 0 1 ≠ 0) :
    ∃ H : M, H.det ≠ 0 ∧ H.transpose * pfaffianCoordinateMatrices x 0 * H =
      pivotMatrix (pfaffianCoordinateMatrices x 0 0 1) := by
  let A := pfaffianCoordinateMatrices x 0
  let a := A 0 1
  let r := fun j => A 1 j / a
  let s := fun j => A 0 j / a
  refine ⟨pivotBasis r s,by rw [pivotBasis_det]; exact one_ne_zero,?_⟩
  apply pivotBasis_normal A a
  · exact fun i j => congrArg (fun Z => Z i j) (pfaffianCoordinateMatrices_skew x 0)
  · intro i; fin_cases i <;> rfl
  · rfl
  · exact fun j => (mul_div_cancel₀ _ ha).symm
  · exact fun j => (mul_div_cancel₀ _ ha).symm
  · exact node_pivot_relation x hm
  · exact fun _ h => (mul_eq_zero.mp h).resolve_left ha

theorem node_pivot_permutation (A : M) (ha : A ≠ 0) (hd : ∀ i, A i i = 0) :
    ∃ H : M, H.det ≠ 0 ∧ (H.transpose * A * H) 0 1 ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  have hij : i ≠ j := fun e => hj (by rw [e,hd]; rfl)
  let τ := Equiv.swap 0 i
  let σ : Equiv.Perm N := (Equiv.swap 1 (τ j)).trans τ
  have hs : σ 0 = i := by
    have h₀ : τ j ≠ 0 := fun e => hij (τ.injective ((Equiv.swap_apply_right 0 i).trans e.symm))
    simp [σ,Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 5) ≠ 1) h₀.symm,τ]
  have ht : σ 1 = j := by simp [σ,τ]
  refine ⟨Equiv.Perm.permMatrix (R:=F) σ.symm,?_,?_⟩
  · rw [det_permutation]
    exact (Units.isUnit _ |>.map (Int.castRingHom F)).ne_zero
  · rw [pivot_permutation,Equiv.symm_symm,hs,ht]
    exact hj

theorem node_pivot_transform (h₂ : (2:F) ≠ 0) (x : Fin 50 → F) (H : M) :
    pfaffianCoordinateMatrices (pfaffianVectorTransform x 1 H) 0 =
      H.transpose * pfaffianCoordinateMatrices x 0 * H := by
  rw [← coordinate_eval,residue_form_transform h₂,one_mulVec,coordinate_eval]


theorem node_pivot_normalize (h₂ : (2:F) ≠ 0) (x : Fin 50 → F)
    (hm : NodeMarked x) (hs : NodeSimple x) (hn : pfaffianCoordinateMatrices x 0 ≠ 0) :
    ∃ (H : M) (a : F), H.det ≠ 0 ∧ a ≠ 0 ∧
      let y := pfaffianVectorTransform x 1 H
      NodeMarked y ∧ NodeSimple y ∧ pfaffianCoordinateMatrices y 0 = pivotMatrix a := by
  obtain ⟨H,hH,hp⟩ := node_pivot_permutation _ hn (fun i => by fin_cases i <;> rfl)
  let y := pfaffianVectorTransform x 1 H
  have hy : NodeMarked y := node_marked_change_field h₂ x hs hm 1 H (by simp) (by rw [←mulVec_single_one,one_mulVec])
  have ha : pfaffianCoordinateMatrices y 0 0 1 ≠ 0 := by
    unfold y
    rw [node_pivot_transform h₂]
    exact hp
  obtain ⟨B,hB,he⟩ := node_pivot_matrix y hy ha
  refine ⟨H * B,_,by rw [det_mul]; exact mul_ne_zero hH hB,ha,?_,?_,?_⟩
  · exact node_marked_change_field h₂ x hs hm _ _ (by simp) (by rw [←mulVec_single_one,one_mulVec])
  · exact node_simple_change h₂ x hs _ _ (by simp) (by rw [det_mul]; exact mul_ne_zero hH hB)
  · rw [← show (1 : M) * 1 = 1 by simp,←pfaffianVectorTransform_mul_two_ne_zero h₂,
      node_pivot_transform h₂]
    exact he


theorem node_pivot_minor (x : Fin 50 → F) (hm : NodeMarked x) (a : F) (ha : a ≠ 0)
    (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a) (l : Fin 10) :
    let p := pfaffianOmegaComplement l
    (Matrix.of ![pivotRow x p.1,pivotRow x p.2.1,pivotRow x p.2.2.1]).det = 0 := by
  intro p
  have h := congrFun ((node_marked_iff x).mp hm) (Fin.natAdd 5 l)
  change pfaffianDiscriminantMatrix x (Fin.natAdd 5 l) 0 = 0 at h
  rw [pfaffianDiscriminantMatrix,dite_eq_right (show ¬ (Fin.natAdd 5 l).val < 5 by simp)] at h
  rw [show (⟨(Fin.natAdd 5 l).val - 5, by simp⟩ : Fin 10) = l by ext; simp] at h
  simp only [orderedQuadraticCoeff,show pfaffianQuadraticMonomial 0 = (0,0) from rfl,ite_true,add_zero,
    pivot_omega x a hM] at h
  have hp : (p.2.2.2:F) ≠ 0 := by
    unfold p
    fin_cases l <;> norm_num [pfaffianOmegaComplement]
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (neg_ne_zero.mpr hp) (pow_ne_zero _ ha))

theorem node_pivot_minors (x : Fin 50 → F) (hm : NodeMarked x) (a : F) (ha : a ≠ 0)
    (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a) (i j k : N)
    (hij : i < j) (hjk : j < k) :
    (Matrix.of ![pivotRow x i,pivotRow x j,pivotRow x k]).det = 0 := by
  have h : ∃ l : Fin 10, (pfaffianOmegaComplement l).1 = i ∧
      (pfaffianOmegaComplement l).2.1 = j ∧ (pfaffianOmegaComplement l).2.2.1 = k := by
    exact (show ∀ i j k : N, i < j → j < k → ∃ l : Fin 10,
      (pfaffianOmegaComplement l).1 = i ∧ (pfaffianOmegaComplement l).2.1 = j ∧
      (pfaffianOmegaComplement l).2.2.1 = k by decide) i j k hij hjk
  obtain ⟨l,rfl,rfl,rfl⟩ := h
  exact node_pivot_minor x hm a ha hM l


theorem node_pivot_rank (D : Matrix (Fin 3) N F)
    (h : ∀ i j k : N, i < j → j < k → (Matrix.of ![D.col i,D.col j,D.col k]).det = 0) :
    Module.finrank F (LinearMap.range D.mulVecLin) ≤ 2 := by
  have he := linearIndepOn_empty F D.col
  let hs := Set.empty_subset (Set.univ : Set N)
  let s := he.extend hs
  have hsp := he.span_image_extend_eq_span_image hs
  have hli := he.linearIndepOn_extend hs
  rw [Matrix.range_mulVecLin,← Set.image_univ,← hsp,← Set.range_domRestrict,
    finrank_span_eq_card (show LinearIndependent F (s.domRestrict D.col) from hli),
    ← Set.toFinset_card]
  by_contra hn
  have h3 : 3 ≤ s.toFinset.card := by omega
  let f := s.toFinset.orderEmbOfCardLe h3
  let g : Fin 3 → s := fun i => ⟨f i,by simpa using s.toFinset.orderEmbOfCardLe_mem h3 i⟩
  have hi : Function.Injective g := fun i j e => f.injective (congrArg (fun a : s => a.val) e)
  have hm : LinearIndependent F (Matrix.of ![D.col (f 0),D.col (f 1),D.col (f 2)]).row := by
    have hv : (Matrix.of ![D.col (f 0),D.col (f 1),D.col (f 2)]).row =
        (s.domRestrict D.col) ∘ g := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
    exact (show LinearIndependent F (s.domRestrict D.col) from hli).comp g hi
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hm)).ne_zero
    (h _ _ _ (f.strictMono (by decide : (0:Fin 3)<1)) (f.strictMono (by decide : (1:Fin 3)<2)))


theorem node_pivot_basis (x : Fin 50 → F) (hm : NodeMarked x) (a : F) (ha : a ≠ 0)
    (hM : pfaffianCoordinateMatrices x 0 = pivotMatrix a) :
    ∃ G : M, G.det ≠ 0 ∧ G.col 0 = Pi.single 0 1 ∧
      ∀ i : N, 3 ≤ i → (∑ j, G j i • pivotRow x j) = 0 := by
  let D : Matrix (Fin 3) N F := Matrix.of fun i j => pivotRow x j i
  have h := node_pivot_rank D (node_pivot_minors x hm a ha hM)
  have hr := D.mulVecLin.finrank_range_add_finrank_ker
  have hu : 3 ≤ Module.finrank F (LinearMap.ker D.mulVecLin) := by
    rw [show Module.finrank F (N → F) = 5 by simp] at hr
    omega
  have h₀ : Pi.single 0 (1:F) ∈ LinearMap.ker D.mulVecLin := by
    rw [LinearMap.mem_ker]
    change D *ᵥ _ = 0
    rw [mulVec_single_one]
    change pivotRow x 0 = 0
    rw [pivotRow,hM]
    funext i
    fin_cases i <;> rfl
  obtain ⟨G,hG,hc,hv⟩ := pfaffian_kernel_axes _ hu _ (by simp) h₀
  let σ : S := Equiv.swap 0 2
  refine ⟨G.submatrix id σ,?_,?_,?_⟩
  · rw [det_permute']
    exact mul_ne_zero ((Units.isUnit _ |>.map (Int.castRingHom F)).ne_zero) hG
  · exact hc
  · intro i hi
    have hf := LinearMap.mem_ker.mp (hv i (by omega))
    have he : σ i = i := by fin_cases i <;> first | contradiction | rfl
    change (∑ j, G j (σ i) • pivotRow x j) = 0
    rw [he]
    funext j
    simpa [Matrix.mulVecLin_apply,mulVec,dotProduct,D,Matrix.col,Matrix.of_apply,smul_eq_mul,
      Finset.sum_apply,mul_comm] using congrFun hf j


theorem node_pivot_span (h₂ : (2:F) ≠ 0) (x : Fin 50 → F) (G : M) (r : N) :
    pivotRow (pfaffianVectorTransform x G 1) r = ∑ j, G j r • pivotRow x j := by
  have he (i j : N) : pfaffianCoordinateMatrices (pfaffianVectorTransform x G 1) r i j =
      ∑ a, G a r * pfaffianCoordinateMatrices x a i j := by
    rw [pfaffianVectorTransform_tensor_two_ne_zero h₂,matrixSpanTransform,transpose_one,
      Matrix.one_mul,Matrix.mul_one,Matrix.sum_apply]
    rfl
  funext i
  fin_cases i <;> simp [pivotRow,Finset.sum_apply,he]

theorem node_pivot_frame (h₂ : (2:F) ≠ 0) (x : Fin 50 → F)
    (hm : NodeMarked x) (hs : NodeSimple x) (hn : pfaffianCoordinateMatrices x 0 ≠ 0) :
    ∃ (G H : M) (a : F), G.det ≠ 0 ∧ H.det ≠ 0 ∧ a ≠ 0 ∧
      let y := pfaffianVectorTransform x G H
      NodeMarked y ∧ NodeSimple y ∧ pfaffianCoordinateMatrices y 0 = pivotMatrix a ∧
        pivotRow y 3 = 0 ∧ pivotRow y 4 = 0 := by
  obtain ⟨H,a,hH,ha,hm',hs',hM⟩ := node_pivot_normalize h₂ x hm hs hn
  let z := pfaffianVectorTransform x 1 H
  obtain ⟨G,hG,hc,hp⟩ := node_pivot_basis z hm' a ha hM
  have he : pfaffianVectorTransform x G H = pfaffianVectorTransform z G 1 := by
    unfold z
    rw [pfaffianVectorTransform_mul_two_ne_zero h₂,one_mul,mul_one]
  refine ⟨G,H,a,hG,hH,ha,?_,?_,?_,?_,?_⟩
  · rw [he]
    exact node_marked_change_field h₂ z hs' hm' G 1 hG hc
  · exact node_simple_change h₂ x hs G H hG hH
  · rw [he,← coordinate_eval,residue_form_transform h₂,transpose_one,one_mul,mul_one,
      mulVec_single_one,hc,coordinate_eval]
    exact hM
  · rw [he,node_pivot_span h₂]
    exact hp _ (by decide)
  · rw [he,node_pivot_span h₂]
    exact hp _ (by decide)

end SelmerRank.HigherRecord
