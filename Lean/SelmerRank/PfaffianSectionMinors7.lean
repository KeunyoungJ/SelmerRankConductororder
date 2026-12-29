import SelmerRank.PfaffianSectionMinors6

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def pfaffianSectionMinor42 (A B : R) : Matrix (Fin 8) (Fin 8) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,4,6,8,9,10,11,12] ![0,1,3,7,9,10,11,12]

theorem pfaffianSectionMinor42_det (A B : R) : (pfaffianSectionMinor42 A B).det=-24*A^3-144*B^2 := by
  let M := pfaffianSectionMinor42 A B
  let T (j : Fin 8) : R := (-1:R)^((5:Fin 8).val+j.val)*M (5:Fin 8) j*(M.submatrix (5:Fin 8).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 5]
  change (∑ j,T j)=-24*A^3-144*B^2
  let J : Finset (Fin 8) := {5}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (5:Fin 8) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs5 : M.submatrix (5:Fin 8).succAbove (5:Fin 8).succAbove=pfaffianSectionMinor41 A B := by
    unfold M pfaffianSectionMinor42 pfaffianSectionMinor41
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,6,8,9,10,11,12] : Fin 8→Fin 15) ∘ (5:Fin 8).succAbove=![2,4,6,8,9,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,3,7,9,10,11,12] : Fin 8→Fin 15) ∘ (5:Fin 8).succAbove=![0,1,3,7,9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht5 : T 5=(-1:R)^10*(1)*(pfaffianSectionMinor41 A B).det := by
    unfold T
    rw [hs5]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht5,pfaffianSectionMinor41_det]
  ring


def pfaffianSectionMinor43 (A B : R) : Matrix (Fin 8) (Fin 8) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,4,6,8,9,10,11,12] ![0,1,3,7,8,9,11,12]

theorem pfaffianSectionMinor43_det (A B : R) : (pfaffianSectionMinor43 A B).det=24*A^3+144*B^2 := by
  let M := pfaffianSectionMinor43 A B
  let T (j : Fin 8) : R := (-1:R)^((5:Fin 8).val+j.val)*M (5:Fin 8) j*(M.submatrix (5:Fin 8).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 5]
  change (∑ j,T j)=24*A^3+144*B^2
  let J : Finset (Fin 8) := {4}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (5:Fin 8) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs4 : M.submatrix (5:Fin 8).succAbove (4:Fin 8).succAbove=pfaffianSectionMinor41 A B := by
    unfold M pfaffianSectionMinor43 pfaffianSectionMinor41
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,6,8,9,10,11,12] : Fin 8→Fin 15) ∘ (5:Fin 8).succAbove=![2,4,6,8,9,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,3,7,8,9,11,12] : Fin 8→Fin 15) ∘ (4:Fin 8).succAbove=![0,1,3,7,9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht4 : T 4=(-1:R)^9*(1)*(pfaffianSectionMinor41 A B).det := by
    unfold T
    rw [hs4]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht4,pfaffianSectionMinor41_det]
  ring


def pfaffianSectionMinor44 (A B : R) : Matrix (Fin 9) (Fin 9) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,3,4,6,8,9,10,11,12] ![0,1,3,7,8,9,10,11,12]

theorem pfaffianSectionMinor44_det (A B : R) : (pfaffianSectionMinor44 A B).det=48*A^3+288*B^2 := by
  let M := pfaffianSectionMinor44 A B
  let T (j : Fin 9) : R := (-1:R)^((1:Fin 9).val+j.val)*M (1:Fin 9) j*(M.submatrix (1:Fin 9).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 1]
  change (∑ j,T j)=48*A^3+288*B^2
  let J : Finset (Fin 9) := {4,6}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (1:Fin 9) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs4 : M.submatrix (1:Fin 9).succAbove (4:Fin 9).succAbove=pfaffianSectionMinor42 A B := by
    unfold M pfaffianSectionMinor44 pfaffianSectionMinor42
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,3,4,6,8,9,10,11,12] : Fin 9→Fin 15) ∘ (1:Fin 9).succAbove=![2,4,6,8,9,10,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,3,7,8,9,10,11,12] : Fin 9→Fin 15) ∘ (4:Fin 9).succAbove=![0,1,3,7,9,10,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht4 : T 4=(-1:R)^5*(1)*(pfaffianSectionMinor42 A B).det := by
    unfold T
    rw [hs4]
    rfl
  have hs6 : M.submatrix (1:Fin 9).succAbove (6:Fin 9).succAbove=pfaffianSectionMinor43 A B := by
    unfold M pfaffianSectionMinor44 pfaffianSectionMinor43
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,3,4,6,8,9,10,11,12] : Fin 9→Fin 15) ∘ (1:Fin 9).succAbove=![2,4,6,8,9,10,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,3,7,8,9,10,11,12] : Fin 9→Fin 15) ∘ (6:Fin 9).succAbove=![0,1,3,7,8,9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht6 : T 6=(-1:R)^7*(-1)*(pfaffianSectionMinor43 A B).det := by
    unfold T
    rw [hs6]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht4,pfaffianSectionMinor42_det,ht6,pfaffianSectionMinor43_det]
  ring


def pfaffianSectionMinor45 (A B : R) : Matrix (Fin 10) (Fin 10) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,3,4,6,7,8,9,10,11,12] ![0,1,3,6,7,8,9,10,11,12]

theorem pfaffianSectionMinor45_det (A B : R) : (pfaffianSectionMinor45 A B).det=-144*A^3-864*B^2 := by
  let M := pfaffianSectionMinor45 A B
  let T (j : Fin 10) : R := (-1:R)^((4:Fin 10).val+j.val)*M (4:Fin 10) j*(M.submatrix (4:Fin 10).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 4]
  change (∑ j,T j)=-144*A^3-864*B^2
  let J : Finset (Fin 10) := {3}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (4:Fin 10) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs3 : M.submatrix (4:Fin 10).succAbove (3:Fin 10).succAbove=pfaffianSectionMinor44 A B := by
    unfold M pfaffianSectionMinor45 pfaffianSectionMinor44
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,3,4,6,7,8,9,10,11,12] : Fin 10→Fin 15) ∘ (4:Fin 10).succAbove=![2,3,4,6,8,9,10,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,3,6,7,8,9,10,11,12] : Fin 10→Fin 15) ∘ (3:Fin 10).succAbove=![0,1,3,7,8,9,10,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht3 : T 3=(-1:R)^7*(3)*(pfaffianSectionMinor44 A B).det := by
    unfold T
    rw [hs3]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht3,pfaffianSectionMinor44_det]
  ring


def pfaffianSectionMinor46 (A B : R) : Matrix (Fin 10) (Fin 10) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,3,4,6,7,8,9,10,11,12] ![0,1,3,4,7,8,9,10,11,12]

theorem pfaffianSectionMinor46_det (A B : R) : (pfaffianSectionMinor46 A B).det=-48*A^3-288*B^2 := by
  let M := pfaffianSectionMinor46 A B
  let T (j : Fin 10) : R := (-1:R)^((4:Fin 10).val+j.val)*M (4:Fin 10) j*(M.submatrix (4:Fin 10).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 4]
  change (∑ j,T j)=-48*A^3-288*B^2
  let J : Finset (Fin 10) := {3}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (4:Fin 10) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs3 : M.submatrix (4:Fin 10).succAbove (3:Fin 10).succAbove=pfaffianSectionMinor44 A B := by
    unfold M pfaffianSectionMinor46 pfaffianSectionMinor44
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,3,4,6,7,8,9,10,11,12] : Fin 10→Fin 15) ∘ (4:Fin 10).succAbove=![2,3,4,6,8,9,10,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,3,4,7,8,9,10,11,12] : Fin 10→Fin 15) ∘ (3:Fin 10).succAbove=![0,1,3,7,8,9,10,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht3 : T 3=(-1:R)^7*(1)*(pfaffianSectionMinor44 A B).det := by
    unfold T
    rw [hs3]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht3,pfaffianSectionMinor44_det]
  ring


def pfaffianSectionMinor47 (A B : R) : Matrix (Fin 11) (Fin 11) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![1,2,3,4,6,7,8,9,10,11,12] ![0,1,3,4,6,7,8,9,10,11,12]

theorem pfaffianSectionMinor47_det (A B : R) : (pfaffianSectionMinor47 A B).det=-192*A^3-1152*B^2 := by
  let M := pfaffianSectionMinor47 A B
  let T (j : Fin 11) : R := (-1:R)^((0:Fin 11).val+j.val)*M (0:Fin 11) j*(M.submatrix (0:Fin 11).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 0]
  change (∑ j,T j)=-192*A^3-1152*B^2
  let J : Finset (Fin 11) := {3,4}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (0:Fin 11) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs3 : M.submatrix (0:Fin 11).succAbove (3:Fin 11).succAbove=pfaffianSectionMinor45 A B := by
    unfold M pfaffianSectionMinor47 pfaffianSectionMinor45
    rw [Matrix.submatrix_submatrix]
    have hr : (![1,2,3,4,6,7,8,9,10,11,12] : Fin 11→Fin 15) ∘ (0:Fin 11).succAbove=![2,3,4,6,7,8,9,10,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,3,4,6,7,8,9,10,11,12] : Fin 11→Fin 15) ∘ (3:Fin 11).succAbove=![0,1,3,6,7,8,9,10,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht3 : T 3=(-1:R)^3*(-1)*(pfaffianSectionMinor45 A B).det := by
    unfold T
    rw [hs3]
    rfl
  have hs4 : M.submatrix (0:Fin 11).succAbove (4:Fin 11).succAbove=pfaffianSectionMinor46 A B := by
    unfold M pfaffianSectionMinor47 pfaffianSectionMinor46
    rw [Matrix.submatrix_submatrix]
    have hr : (![1,2,3,4,6,7,8,9,10,11,12] : Fin 11→Fin 15) ∘ (0:Fin 11).succAbove=![2,3,4,6,7,8,9,10,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,3,4,6,7,8,9,10,11,12] : Fin 11→Fin 15) ∘ (4:Fin 11).succAbove=![0,1,3,4,7,8,9,10,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht4 : T 4=(-1:R)^4*(1)*(pfaffianSectionMinor46 A B).det := by
    unfold T
    rw [hs4]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht3,pfaffianSectionMinor45_det,ht4,pfaffianSectionMinor46_det]
  ring

end SelmerRank
