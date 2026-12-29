import SelmerRank.PfaffianSectionMinors3

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def pfaffianSectionMinor24 (A B : R) : Matrix (Fin 7) (Fin 7) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,4,6,8,9,11,12] ![0,1,5,7,9,11,12]

theorem pfaffianSectionMinor24_det (A B : R) : (pfaffianSectionMinor24 A B).det=-40*A^3-288*B^2 := by
  let M := pfaffianSectionMinor24 A B
  let T (j : Fin 7) : R := (-1:R)^((2:Fin 7).val+j.val)*M (2:Fin 7) j*(M.submatrix (2:Fin 7).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 2]
  change (∑ j,T j)=-40*A^3-288*B^2
  let J : Finset (Fin 7) := {0,2}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (2:Fin 7) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs0 : M.submatrix (2:Fin 7).succAbove (0:Fin 7).succAbove=pfaffianSectionMinor11 A B := by
    unfold M pfaffianSectionMinor24 pfaffianSectionMinor11
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,6,8,9,11,12] : Fin 7→Fin 15) ∘ (2:Fin 7).succAbove=![2,4,8,9,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,5,7,9,11,12] : Fin 7→Fin 15) ∘ (0:Fin 7).succAbove=![1,5,7,9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht0 : T 0=(-1:R)^2*(A)*(pfaffianSectionMinor11 A B).det := by
    unfold T
    rw [hs0]
    rfl
  have hs2 : M.submatrix (2:Fin 7).succAbove (2:Fin 7).succAbove=pfaffianSectionMinor23 A B := by
    unfold M pfaffianSectionMinor24 pfaffianSectionMinor23
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,6,8,9,11,12] : Fin 7→Fin 15) ∘ (2:Fin 7).succAbove=![2,4,8,9,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,5,7,9,11,12] : Fin 7→Fin 15) ∘ (2:Fin 7).succAbove=![0,1,7,9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht2 : T 2=(-1:R)^4*(2)*(pfaffianSectionMinor23 A B).det := by
    unfold T
    rw [hs2]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht0,pfaffianSectionMinor11_det,ht2,pfaffianSectionMinor23_det]
  ring


def pfaffianSectionMinor25 (A B : R) : Matrix (Fin 8) (Fin 8) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,4,6,8,9,10,11,12] ![0,1,5,7,9,10,11,12]

theorem pfaffianSectionMinor25_det (A B : R) : (pfaffianSectionMinor25 A B).det=-40*A^3-288*B^2 := by
  let M := pfaffianSectionMinor25 A B
  let T (j : Fin 8) : R := (-1:R)^((5:Fin 8).val+j.val)*M (5:Fin 8) j*(M.submatrix (5:Fin 8).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 5]
  change (∑ j,T j)=-40*A^3-288*B^2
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
  have hs5 : M.submatrix (5:Fin 8).succAbove (5:Fin 8).succAbove=pfaffianSectionMinor24 A B := by
    unfold M pfaffianSectionMinor25 pfaffianSectionMinor24
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,6,8,9,10,11,12] : Fin 8→Fin 15) ∘ (5:Fin 8).succAbove=![2,4,6,8,9,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,5,7,9,10,11,12] : Fin 8→Fin 15) ∘ (5:Fin 8).succAbove=![0,1,5,7,9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht5 : T 5=(-1:R)^10*(1)*(pfaffianSectionMinor24 A B).det := by
    unfold T
    rw [hs5]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht5,pfaffianSectionMinor24_det]
  ring


def pfaffianSectionMinor26 (A B : R) : Matrix (Fin 8) (Fin 8) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,4,6,8,9,10,11,12] ![0,1,5,7,8,9,11,12]

theorem pfaffianSectionMinor26_det (A B : R) : (pfaffianSectionMinor26 A B).det=40*A^3+288*B^2 := by
  let M := pfaffianSectionMinor26 A B
  let T (j : Fin 8) : R := (-1:R)^((5:Fin 8).val+j.val)*M (5:Fin 8) j*(M.submatrix (5:Fin 8).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 5]
  change (∑ j,T j)=40*A^3+288*B^2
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
  have hs4 : M.submatrix (5:Fin 8).succAbove (4:Fin 8).succAbove=pfaffianSectionMinor24 A B := by
    unfold M pfaffianSectionMinor26 pfaffianSectionMinor24
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,6,8,9,10,11,12] : Fin 8→Fin 15) ∘ (5:Fin 8).succAbove=![2,4,6,8,9,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,5,7,8,9,11,12] : Fin 8→Fin 15) ∘ (4:Fin 8).succAbove=![0,1,5,7,9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht4 : T 4=(-1:R)^9*(1)*(pfaffianSectionMinor24 A B).det := by
    unfold T
    rw [hs4]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht4,pfaffianSectionMinor24_det]
  ring


def pfaffianSectionMinor27 (A B : R) : Matrix (Fin 9) (Fin 9) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,3,4,6,8,9,10,11,12] ![0,1,5,7,8,9,10,11,12]

theorem pfaffianSectionMinor27_det (A B : R) : (pfaffianSectionMinor27 A B).det=80*A^3+576*B^2 := by
  let M := pfaffianSectionMinor27 A B
  let T (j : Fin 9) : R := (-1:R)^((1:Fin 9).val+j.val)*M (1:Fin 9) j*(M.submatrix (1:Fin 9).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 1]
  change (∑ j,T j)=80*A^3+576*B^2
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
  have hs4 : M.submatrix (1:Fin 9).succAbove (4:Fin 9).succAbove=pfaffianSectionMinor25 A B := by
    unfold M pfaffianSectionMinor27 pfaffianSectionMinor25
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,3,4,6,8,9,10,11,12] : Fin 9→Fin 15) ∘ (1:Fin 9).succAbove=![2,4,6,8,9,10,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,5,7,8,9,10,11,12] : Fin 9→Fin 15) ∘ (4:Fin 9).succAbove=![0,1,5,7,9,10,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht4 : T 4=(-1:R)^5*(1)*(pfaffianSectionMinor25 A B).det := by
    unfold T
    rw [hs4]
    rfl
  have hs6 : M.submatrix (1:Fin 9).succAbove (6:Fin 9).succAbove=pfaffianSectionMinor26 A B := by
    unfold M pfaffianSectionMinor27 pfaffianSectionMinor26
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,3,4,6,8,9,10,11,12] : Fin 9→Fin 15) ∘ (1:Fin 9).succAbove=![2,4,6,8,9,10,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,5,7,8,9,10,11,12] : Fin 9→Fin 15) ∘ (6:Fin 9).succAbove=![0,1,5,7,8,9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht6 : T 6=(-1:R)^7*(-1)*(pfaffianSectionMinor26 A B).det := by
    unfold T
    rw [hs6]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht4,pfaffianSectionMinor25_det,ht6,pfaffianSectionMinor26_det]
  ring


def pfaffianSectionMinor28 (A B : R) : Matrix (Fin 10) (Fin 10) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,3,4,6,7,8,9,10,11,12] ![0,1,5,6,7,8,9,10,11,12]

theorem pfaffianSectionMinor28_det (A B : R) : (pfaffianSectionMinor28 A B).det=-240*A^3-1728*B^2 := by
  let M := pfaffianSectionMinor28 A B
  let T (j : Fin 10) : R := (-1:R)^((4:Fin 10).val+j.val)*M (4:Fin 10) j*(M.submatrix (4:Fin 10).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 4]
  change (∑ j,T j)=-240*A^3-1728*B^2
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
  have hs3 : M.submatrix (4:Fin 10).succAbove (3:Fin 10).succAbove=pfaffianSectionMinor27 A B := by
    unfold M pfaffianSectionMinor28 pfaffianSectionMinor27
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,3,4,6,7,8,9,10,11,12] : Fin 10→Fin 15) ∘ (4:Fin 10).succAbove=![2,3,4,6,8,9,10,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,5,6,7,8,9,10,11,12] : Fin 10→Fin 15) ∘ (3:Fin 10).succAbove=![0,1,5,7,8,9,10,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht3 : T 3=(-1:R)^7*(3)*(pfaffianSectionMinor27 A B).det := by
    unfold T
    rw [hs3]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht3,pfaffianSectionMinor27_det]
  ring


def pfaffianSectionMinor29 (A B : R) : Matrix (Fin 10) (Fin 10) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,3,4,6,7,8,9,10,11,12] ![0,1,4,5,7,8,9,10,11,12]

theorem pfaffianSectionMinor29_det (A B : R) : (pfaffianSectionMinor29 A B).det=80*A^3+576*B^2 := by
  let M := pfaffianSectionMinor29 A B
  let T (j : Fin 10) : R := (-1:R)^((4:Fin 10).val+j.val)*M (4:Fin 10) j*(M.submatrix (4:Fin 10).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 4]
  change (∑ j,T j)=80*A^3+576*B^2
  let J : Finset (Fin 10) := {2}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (4:Fin 10) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs2 : M.submatrix (4:Fin 10).succAbove (2:Fin 10).succAbove=pfaffianSectionMinor27 A B := by
    unfold M pfaffianSectionMinor29 pfaffianSectionMinor27
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,3,4,6,7,8,9,10,11,12] : Fin 10→Fin 15) ∘ (4:Fin 10).succAbove=![2,3,4,6,8,9,10,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,4,5,7,8,9,10,11,12] : Fin 10→Fin 15) ∘ (2:Fin 10).succAbove=![0,1,5,7,8,9,10,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht2 : T 2=(-1:R)^6*(1)*(pfaffianSectionMinor27 A B).det := by
    unfold T
    rw [hs2]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht2,pfaffianSectionMinor27_det]
  ring

end SelmerRank
