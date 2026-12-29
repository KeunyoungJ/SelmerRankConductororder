import SelmerRank.PfaffianSectionMinors2

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def pfaffianSectionMinor18 (A B : R) : Matrix (Fin 4) (Fin 4) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,8,9,11] ![0,7,9,12]

theorem pfaffianSectionMinor18_det (A B : R) : (pfaffianSectionMinor18 A B).det=24*B := by
  let M := pfaffianSectionMinor18 A B
  let T (j : Fin 4) : R := (-1:R)^((3:Fin 4).val+j.val)*M (3:Fin 4) j*(M.submatrix (3:Fin 4).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 3]
  change (∑ j,T j)=24*B
  let J : Finset (Fin 4) := {3}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (3:Fin 4) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs3 : M.submatrix (3:Fin 4).succAbove (3:Fin 4).succAbove=pfaffianSectionMinor17 A B := by
    unfold M pfaffianSectionMinor18 pfaffianSectionMinor17
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,8,9,11] : Fin 4→Fin 15) ∘ (3:Fin 4).succAbove=![2,8,9] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,7,9,12] : Fin 4→Fin 15) ∘ (3:Fin 4).succAbove=![0,7,9] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht3 : T 3=(-1:R)^6*(2)*(pfaffianSectionMinor17 A B).det := by
    unfold T
    rw [hs3]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht3,pfaffianSectionMinor17_det]
  ring


def pfaffianSectionMinor19 (A B : R) : Matrix (Fin 4) (Fin 4) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,8,9,11] ![0,7,9,11]

theorem pfaffianSectionMinor19_det (A B : R) : (pfaffianSectionMinor19 A B).det=12*B := by
  let M := pfaffianSectionMinor19 A B
  let T (j : Fin 4) : R := (-1:R)^((3:Fin 4).val+j.val)*M (3:Fin 4) j*(M.submatrix (3:Fin 4).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 3]
  change (∑ j,T j)=12*B
  let J : Finset (Fin 4) := {3}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (3:Fin 4) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs3 : M.submatrix (3:Fin 4).succAbove (3:Fin 4).succAbove=pfaffianSectionMinor17 A B := by
    unfold M pfaffianSectionMinor19 pfaffianSectionMinor17
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,8,9,11] : Fin 4→Fin 15) ∘ (3:Fin 4).succAbove=![2,8,9] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,7,9,11] : Fin 4→Fin 15) ∘ (3:Fin 4).succAbove=![0,7,9] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht3 : T 3=(-1:R)^6*(1)*(pfaffianSectionMinor17 A B).det := by
    unfold T
    rw [hs3]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht3,pfaffianSectionMinor17_det]
  ring


def pfaffianSectionMinor20 (A B : R) : Matrix (Fin 5) (Fin 5) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,4,8,9,11] ![0,7,9,11,12]

theorem pfaffianSectionMinor20_det (A B : R) : (pfaffianSectionMinor20 A B).det=-36*B := by
  let M := pfaffianSectionMinor20 A B
  let T (j : Fin 5) : R := (-1:R)^((1:Fin 5).val+j.val)*M (1:Fin 5) j*(M.submatrix (1:Fin 5).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 1]
  change (∑ j,T j)=-36*B
  let J : Finset (Fin 5) := {3,4}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (1:Fin 5) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs3 : M.submatrix (1:Fin 5).succAbove (3:Fin 5).succAbove=pfaffianSectionMinor18 A B := by
    unfold M pfaffianSectionMinor20 pfaffianSectionMinor18
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,9,11] : Fin 5→Fin 15) ∘ (1:Fin 5).succAbove=![2,8,9,11] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,7,9,11,12] : Fin 5→Fin 15) ∘ (3:Fin 5).succAbove=![0,7,9,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht3 : T 3=(-1:R)^4*(-1)*(pfaffianSectionMinor18 A B).det := by
    unfold T
    rw [hs3]
    rfl
  have hs4 : M.submatrix (1:Fin 5).succAbove (4:Fin 5).succAbove=pfaffianSectionMinor19 A B := by
    unfold M pfaffianSectionMinor20 pfaffianSectionMinor19
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,9,11] : Fin 5→Fin 15) ∘ (1:Fin 5).succAbove=![2,8,9,11] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,7,9,11,12] : Fin 5→Fin 15) ∘ (4:Fin 5).succAbove=![0,7,9,11] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht4 : T 4=(-1:R)^5*(1)*(pfaffianSectionMinor19 A B).det := by
    unfold T
    rw [hs4]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht3,pfaffianSectionMinor18_det,ht4,pfaffianSectionMinor19_det]
  ring


def pfaffianSectionMinor21 (A B : R) : Matrix (Fin 4) (Fin 4) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,8,9,11] ![0,1,7,9]

theorem pfaffianSectionMinor21_det (A B : R) : (pfaffianSectionMinor21 A B).det=-12*B^2 := by
  let M := pfaffianSectionMinor21 A B
  let T (j : Fin 4) : R := (-1:R)^((3:Fin 4).val+j.val)*M (3:Fin 4) j*(M.submatrix (3:Fin 4).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 3]
  change (∑ j,T j)=-12*B^2
  let J : Finset (Fin 4) := {1}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (3:Fin 4) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs1 : M.submatrix (3:Fin 4).succAbove (1:Fin 4).succAbove=pfaffianSectionMinor17 A B := by
    unfold M pfaffianSectionMinor21 pfaffianSectionMinor17
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,8,9,11] : Fin 4→Fin 15) ∘ (3:Fin 4).succAbove=![2,8,9] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,7,9] : Fin 4→Fin 15) ∘ (1:Fin 4).succAbove=![0,7,9] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht1 : T 1=(-1:R)^4*(-B)*(pfaffianSectionMinor17 A B).det := by
    unfold T
    rw [hs1]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht1,pfaffianSectionMinor17_det]
  ring


def pfaffianSectionMinor22 (A B : R) : Matrix (Fin 5) (Fin 5) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,4,8,9,11] ![0,1,7,9,12]

theorem pfaffianSectionMinor22_det (A B : R) : (pfaffianSectionMinor22 A B).det=36*B^2 := by
  let M := pfaffianSectionMinor22 A B
  let T (j : Fin 5) : R := (-1:R)^((1:Fin 5).val+j.val)*M (1:Fin 5) j*(M.submatrix (1:Fin 5).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 1]
  change (∑ j,T j)=36*B^2
  let J : Finset (Fin 5) := {1,4}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (1:Fin 5) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs1 : M.submatrix (1:Fin 5).succAbove (1:Fin 5).succAbove=pfaffianSectionMinor18 A B := by
    unfold M pfaffianSectionMinor22 pfaffianSectionMinor18
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,9,11] : Fin 5→Fin 15) ∘ (1:Fin 5).succAbove=![2,8,9,11] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,7,9,12] : Fin 5→Fin 15) ∘ (1:Fin 5).succAbove=![0,7,9,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht1 : T 1=(-1:R)^2*(B)*(pfaffianSectionMinor18 A B).det := by
    unfold T
    rw [hs1]
    rfl
  have hs4 : M.submatrix (1:Fin 5).succAbove (4:Fin 5).succAbove=pfaffianSectionMinor21 A B := by
    unfold M pfaffianSectionMinor22 pfaffianSectionMinor21
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,9,11] : Fin 5→Fin 15) ∘ (1:Fin 5).succAbove=![2,8,9,11] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,7,9,12] : Fin 5→Fin 15) ∘ (4:Fin 5).succAbove=![0,1,7,9] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht4 : T 4=(-1:R)^5*(1)*(pfaffianSectionMinor21 A B).det := by
    unfold T
    rw [hs4]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht1,pfaffianSectionMinor18_det,ht4,pfaffianSectionMinor21_det]
  ring


def pfaffianSectionMinor23 (A B : R) : Matrix (Fin 6) (Fin 6) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,4,8,9,11,12] ![0,1,7,9,11,12]

theorem pfaffianSectionMinor23_det (A B : R) : (pfaffianSectionMinor23 A B).det=-144*B^2 := by
  let M := pfaffianSectionMinor23 A B
  let T (j : Fin 6) : R := (-1:R)^((5:Fin 6).val+j.val)*M (5:Fin 6) j*(M.submatrix (5:Fin 6).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 5]
  change (∑ j,T j)=-144*B^2
  let J : Finset (Fin 6) := {1,4}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (5:Fin 6) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs1 : M.submatrix (5:Fin 6).succAbove (1:Fin 6).succAbove=pfaffianSectionMinor20 A B := by
    unfold M pfaffianSectionMinor23 pfaffianSectionMinor20
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,9,11,12] : Fin 6→Fin 15) ∘ (5:Fin 6).succAbove=![2,4,8,9,11] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,7,9,11,12] : Fin 6→Fin 15) ∘ (1:Fin 6).succAbove=![0,7,9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht1 : T 1=(-1:R)^6*(3*B)*(pfaffianSectionMinor20 A B).det := by
    unfold T
    rw [hs1]
    rfl
  have hs4 : M.submatrix (5:Fin 6).succAbove (4:Fin 6).succAbove=pfaffianSectionMinor22 A B := by
    unfold M pfaffianSectionMinor23 pfaffianSectionMinor22
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,9,11,12] : Fin 6→Fin 15) ∘ (5:Fin 6).succAbove=![2,4,8,9,11] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,7,9,11,12] : Fin 6→Fin 15) ∘ (4:Fin 6).succAbove=![0,1,7,9,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht4 : T 4=(-1:R)^9*(1)*(pfaffianSectionMinor22 A B).det := by
    unfold T
    rw [hs4]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht1,pfaffianSectionMinor20_det,ht4,pfaffianSectionMinor22_det]
  ring

end SelmerRank
