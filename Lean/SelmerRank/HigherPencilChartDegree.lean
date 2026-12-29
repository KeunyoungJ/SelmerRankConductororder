import SelmerRank.HigherPencilChart
import SelmerRank.DiscriminantLargePrimeSieve

/-! A determinant certificate excludes the identically singular pencils
from the second incidence count. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F]
local notation "P" => MvPolynomial (Fin 18) F

theorem pencil_det_degree {n : ℕ} (M : Matrix (Fin n) (Fin n) P)
    (d : ℕ) (h : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ n*d := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  rw [show (↑↑(Equiv.Perm.sign σ) : P) = C ((↑(Equiv.Perm.sign σ):ℤ):F) from by simp,totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  exact (Finset.sum_le_sum (fun i _ => h (σ i) i)).trans_eq (by simp)

theorem pencil_block_degree (x : Fin 9 → P) (h : ∀ i, (x i).totalDegree ≤ 1) :
    ∀ i j, (pencilBlock x i j).totalDegree ≤ 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> exact h _

theorem pencil_matrix_degree (x : Fin 9 → P) (h : ∀ i, (x i).totalDegree ≤ 1) :
    ∀ i j, (pencilMatrix x i j).totalDegree ≤ 3 := by
  have hs (i) : (pencilVector x i).totalDegree ≤ 1 := by
    fin_cases i <;> exact h _
  have hv (i) : ((pencilBlock x *ᵥ pencilVector x) i).totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (pencil_block_degree _ h i j) (hs j))
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · change (pencilVector x ⬝ᵥ (pencilBlock x *ᵥ pencilVector x)).totalDegree ≤ 3
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hs k) (hv k))
  · rename_i j
    change (-(pencilBlock x *ᵥ pencilVector x) j).totalDegree ≤ 3
    rw [totalDegree_neg]
    exact (hv j).trans (by decide)
  · rename_i i
    change (-(pencilBlock x *ᵥ pencilVector x) i).totalDegree ≤ 3
    rw [totalDegree_neg]
    exact (hv i).trans (by decide)
  · exact (pencil_block_degree _ h _ _).trans (by decide)

def pencilCertificate {R : Type} [CommRing R] (x y : Fin 9 → R) :=
  (pencilBlock x).det * (pencilBlock y).det * (pencilMatrix x + pencilMatrix y).det

def pencilPolynomial : P :=
  pencilCertificate (fun i => X (Fin.castAdd 9 i)) (fun i => X (Fin.natAdd 9 i))

theorem pencil_certificate_map {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) (x y : Fin 9 → R) :
    f (pencilCertificate x y) = pencilCertificate (f ∘ x) (f ∘ y) := by
  have hb (z : Fin 9 → R) : f.mapMatrix (pencilBlock z) = pencilBlock (f ∘ z) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [pencilCertificate,pencilCertificate,map_mul,map_mul,RingHom.map_det,RingHom.map_det,
    RingHom.map_det,map_add,hb,hb,pencil_matrix_map,pencil_matrix_map]


theorem pencil_polynomial_degree : (pencilPolynomial (F:=F)).totalDegree ≤ 18 := by
  let x : Fin 9 → P := fun i => X (Fin.castAdd 9 i)
  let y : Fin 9 → P := fun i => X (Fin.natAdd 9 i)
  have hx (i) : (x i).totalDegree ≤ 1 := by simp [x]
  have hy (i) : (y i).totalDegree ≤ 1 := by simp [y]
  have hb (z : Fin 9 → P) (hz : ∀ i, (z i).totalDegree ≤ 1) :
      (pencilBlock z).det.totalDegree ≤ 3 := pencil_det_degree _ 1 (pencil_block_degree z hz)
  have he : (pencilMatrix x + pencilMatrix y).det.totalDegree ≤ 12 :=
    pencil_det_degree _ 3 (fun i j => (totalDegree_add _ _).trans
      (max_le (pencil_matrix_degree x hx i j) (pencil_matrix_degree y hy i j)))
  exact (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_mul _ _).trans (Nat.add_le_add (hb x hx) (hb y hy))) he)

theorem pencil_polynomial_eval (z : Fin 18 → F) :
    eval z pencilPolynomial = pencilCertificate (fun i => z (Fin.castAdd 9 i)) (fun i => z (Fin.natAdd 9 i)) := by
  rw [pencilPolynomial,pencil_certificate_map]
  simp [Function.comp_def]

theorem pencil_polynomial_nonzero (h₂ : (2:F) ≠ 0) : pencilPolynomial (F:=F) ≠ 0 := by
  let x : Fin 9 → F := ![0,0,0,1,0,0,1,0,1]
  let y : Fin 9 → F := ![1,0,0,1,0,0,1,0,1]
  have h : pencilCertificate x y = 2^2 := by
    have hx : pencilBlock x = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pencilBlock,x]
    have hy : pencilBlock y = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pencilBlock,y]
    have hm : pencilMatrix x + pencilMatrix y = !![1,-1,0,0;-1,2,0,0;0,0,2,0;0,0,0,2] := by
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [pencilMatrix,hx,hy,pencilVector,x,y,dotProduct,Fin.sum_univ_three]
      all_goals first | (rename_i i j; fin_cases i <;> fin_cases j <;> simp) | (rename_i i; fin_cases i <;> simp)
      all_goals norm_num
    let M : Matrix (Fin 4) (Fin 4) F := !![1,-1,0,0;-1,2,0,0;0,0,2,0;0,0,0,2]
    let N := M.updateRow 1 (M 1 + M 0)
    have hN : N.IsUpperTriangular := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [N,M,updateRow_apply]
    rw [pencilCertificate,hx,hy,hm,det_one,one_mul,one_mul]
    change M.det = _
    rw [←det_updateRow_add_self M (show (1:Fin 4) ≠ 0 by decide),det_of_isUpperTriangular hN]
    norm_num [Fin.prod_univ_succ,N,M,updateRow_apply]
  intro hn
  have he := pencil_polynomial_eval (Fin.append x y)
  rw [hn,map_zero] at he
  simp only [Fin.append_left,Fin.append_right,h] at he
  exact (pow_ne_zero 2 h₂) he.symm


theorem pencil_certificate_card [Fintype F] (h₂ : (2:F) ≠ 0) :
    Fintype.card F ^ 18 - 18 * Fintype.card F ^ 17 ≤
      (Finset.univ.filter fun z : Fin 18 → F =>
        pencilCertificate (fun i => z (Fin.castAdd 9 i)) (fun i => z (Fin.natAdd 9 i)) ≠ 0).card := by
  have h := mvPolynomial_zero_grid_count (by decide : 0 < 18) pencilPolynomial
    (pencil_polynomial_nonzero h₂) Finset.univ Finset.univ_nonempty
  have he : Fintype.piFinset (fun _ : Fin 18 => (Finset.univ : Finset F)) = Finset.univ := by
    ext x
    simp
  rw [he,Finset.card_univ] at h
  simp_rw [pencil_polynomial_eval] at h
  have h' := h.trans (Nat.mul_le_mul_right _ pencil_polynomial_degree)
  have hc := Finset.card_filter_add_card_filter_not (s:=Finset.univ)
    (fun z : Fin 18 → F => pencilCertificate (fun i => z (Fin.castAdd 9 i))
      (fun i => z (Fin.natAdd 9 i)) = 0)
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin] at hc
  apply Nat.sub_le_iff_le_add.mpr
  refine hc.ge.trans ?_
  rw [add_comm]
  refine add_le_add ?_ h'
  apply Finset.card_le_card
  intro z hz
  exact Finset.mem_filter.mpr (Finset.mem_filter.mp hz)

end SelmerRank.HigherRecord
