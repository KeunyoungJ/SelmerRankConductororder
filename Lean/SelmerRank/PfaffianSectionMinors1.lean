import SelmerRank.PfaffianSectionMinors0

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def pfaffianSectionMinor6 (A B : R) : Matrix (Fin 4) (Fin 4) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![4,8,11,12] ![5,9,11,12]

theorem pfaffianSectionMinor6_det (A B : R) : (pfaffianSectionMinor6 A B).det=-5*A := by
  let M := pfaffianSectionMinor6 A B
  let T (j : Fin 4) : R := (-1:R)^((1:Fin 4).val+j.val)*M (1:Fin 4) j*(M.submatrix (1:Fin 4).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 1]
  change (∑ j,T j)=-5*A
  let J : Finset (Fin 4) := {1}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (1:Fin 4) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs1 : M.submatrix (1:Fin 4).succAbove (1:Fin 4).succAbove=pfaffianSectionMinor5 A B := by
    unfold M pfaffianSectionMinor6 pfaffianSectionMinor5
    rw [Matrix.submatrix_submatrix]
    have hr : (![4,8,11,12] : Fin 4→Fin 15) ∘ (1:Fin 4).succAbove=![4,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![5,9,11,12] : Fin 4→Fin 15) ∘ (1:Fin 4).succAbove=![5,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht1 : T 1=(-1:R)^2*(1)*(pfaffianSectionMinor5 A B).det := by
    unfold T
    rw [hs1]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht1,pfaffianSectionMinor5_det]
  ring


def pfaffianSectionMinor7 (A B : R) : Matrix (Fin 4) (Fin 4) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![4,8,11,12] ![5,7,11,12]

theorem pfaffianSectionMinor7_det (A B : R) : (pfaffianSectionMinor7 A B).det=-20*A := by
  let M := pfaffianSectionMinor7 A B
  let T (j : Fin 4) : R := (-1:R)^((1:Fin 4).val+j.val)*M (1:Fin 4) j*(M.submatrix (1:Fin 4).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 1]
  change (∑ j,T j)=-20*A
  let J : Finset (Fin 4) := {1}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (1:Fin 4) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs1 : M.submatrix (1:Fin 4).succAbove (1:Fin 4).succAbove=pfaffianSectionMinor5 A B := by
    unfold M pfaffianSectionMinor7 pfaffianSectionMinor5
    rw [Matrix.submatrix_submatrix]
    have hr : (![4,8,11,12] : Fin 4→Fin 15) ∘ (1:Fin 4).succAbove=![4,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![5,7,11,12] : Fin 4→Fin 15) ∘ (1:Fin 4).succAbove=![5,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht1 : T 1=(-1:R)^2*(4)*(pfaffianSectionMinor5 A B).det := by
    unfold T
    rw [hs1]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht1,pfaffianSectionMinor5_det]
  ring


def pfaffianSectionMinor8 (A B : R) : Matrix (Fin 5) (Fin 5) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,4,8,11,12] ![5,7,9,11,12]

theorem pfaffianSectionMinor8_det (A B : R) : (pfaffianSectionMinor8 A B).det=-25*A := by
  let M := pfaffianSectionMinor8 A B
  let T (j : Fin 5) : R := (-1:R)^((0:Fin 5).val+j.val)*M (0:Fin 5) j*(M.submatrix (0:Fin 5).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 0]
  change (∑ j,T j)=-25*A
  let J : Finset (Fin 5) := {1,2}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (0:Fin 5) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs1 : M.submatrix (0:Fin 5).succAbove (1:Fin 5).succAbove=pfaffianSectionMinor6 A B := by
    unfold M pfaffianSectionMinor8 pfaffianSectionMinor6
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,11,12] : Fin 5→Fin 15) ∘ (0:Fin 5).succAbove=![4,8,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![5,7,9,11,12] : Fin 5→Fin 15) ∘ (1:Fin 5).succAbove=![5,9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht1 : T 1=(-1:R)^1*(-1)*(pfaffianSectionMinor6 A B).det := by
    unfold T
    rw [hs1]
    rfl
  have hs2 : M.submatrix (0:Fin 5).succAbove (2:Fin 5).succAbove=pfaffianSectionMinor7 A B := by
    unfold M pfaffianSectionMinor8 pfaffianSectionMinor7
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,11,12] : Fin 5→Fin 15) ∘ (0:Fin 5).succAbove=![4,8,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![5,7,9,11,12] : Fin 5→Fin 15) ∘ (2:Fin 5).succAbove=![5,7,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht2 : T 2=(-1:R)^2*(1)*(pfaffianSectionMinor7 A B).det := by
    unfold T
    rw [hs2]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht1,pfaffianSectionMinor6_det,ht2,pfaffianSectionMinor7_det]
  ring


def pfaffianSectionMinor9 (A B : R) : Matrix (Fin 4) (Fin 4) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![4,8,11,12] ![1,5,11,12]

theorem pfaffianSectionMinor9_det (A B : R) : (pfaffianSectionMinor9 A B).det=10*A^2 := by
  let M := pfaffianSectionMinor9 A B
  let T (j : Fin 4) : R := (-1:R)^((1:Fin 4).val+j.val)*M (1:Fin 4) j*(M.submatrix (1:Fin 4).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 1]
  change (∑ j,T j)=10*A^2
  let J : Finset (Fin 4) := {0}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (1:Fin 4) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs0 : M.submatrix (1:Fin 4).succAbove (0:Fin 4).succAbove=pfaffianSectionMinor5 A B := by
    unfold M pfaffianSectionMinor9 pfaffianSectionMinor5
    rw [Matrix.submatrix_submatrix]
    have hr : (![4,8,11,12] : Fin 4→Fin 15) ∘ (1:Fin 4).succAbove=![4,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![1,5,11,12] : Fin 4→Fin 15) ∘ (0:Fin 4).succAbove=![5,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht0 : T 0=(-1:R)^1*(2*A)*(pfaffianSectionMinor5 A B).det := by
    unfold T
    rw [hs0]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht0,pfaffianSectionMinor5_det]
  ring


def pfaffianSectionMinor10 (A B : R) : Matrix (Fin 5) (Fin 5) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,4,8,11,12] ![1,5,9,11,12]

theorem pfaffianSectionMinor10_det (A B : R) : (pfaffianSectionMinor10 A B).det=15*A^2 := by
  let M := pfaffianSectionMinor10 A B
  let T (j : Fin 5) : R := (-1:R)^((0:Fin 5).val+j.val)*M (0:Fin 5) j*(M.submatrix (0:Fin 5).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 0]
  change (∑ j,T j)=15*A^2
  let J : Finset (Fin 5) := {0,2}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (0:Fin 5) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs0 : M.submatrix (0:Fin 5).succAbove (0:Fin 5).succAbove=pfaffianSectionMinor6 A B := by
    unfold M pfaffianSectionMinor10 pfaffianSectionMinor6
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,11,12] : Fin 5→Fin 15) ∘ (0:Fin 5).succAbove=![4,8,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![1,5,9,11,12] : Fin 5→Fin 15) ∘ (0:Fin 5).succAbove=![5,9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht0 : T 0=(-1:R)^0*(-A)*(pfaffianSectionMinor6 A B).det := by
    unfold T
    rw [hs0]
    rfl
  have hs2 : M.submatrix (0:Fin 5).succAbove (2:Fin 5).succAbove=pfaffianSectionMinor9 A B := by
    unfold M pfaffianSectionMinor10 pfaffianSectionMinor9
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,11,12] : Fin 5→Fin 15) ∘ (0:Fin 5).succAbove=![4,8,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![1,5,9,11,12] : Fin 5→Fin 15) ∘ (2:Fin 5).succAbove=![1,5,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht2 : T 2=(-1:R)^2*(1)*(pfaffianSectionMinor9 A B).det := by
    unfold T
    rw [hs2]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht0,pfaffianSectionMinor6_det,ht2,pfaffianSectionMinor9_det]
  ring


def pfaffianSectionMinor11 (A B : R) : Matrix (Fin 6) (Fin 6) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,4,8,9,11,12] ![1,5,7,9,11,12]

theorem pfaffianSectionMinor11_det (A B : R) : (pfaffianSectionMinor11 A B).det=-40*A^2 := by
  let M := pfaffianSectionMinor11 A B
  let T (j : Fin 6) : R := (-1:R)^((3:Fin 6).val+j.val)*M (3:Fin 6) j*(M.submatrix (3:Fin 6).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 3]
  change (∑ j,T j)=-40*A^2
  let J : Finset (Fin 6) := {0,2}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (3:Fin 6) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs0 : M.submatrix (3:Fin 6).succAbove (0:Fin 6).succAbove=pfaffianSectionMinor8 A B := by
    unfold M pfaffianSectionMinor11 pfaffianSectionMinor8
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,9,11,12] : Fin 6→Fin 15) ∘ (3:Fin 6).succAbove=![2,4,8,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![1,5,7,9,11,12] : Fin 6→Fin 15) ∘ (0:Fin 6).succAbove=![5,7,9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht0 : T 0=(-1:R)^3*(-A)*(pfaffianSectionMinor8 A B).det := by
    unfold T
    rw [hs0]
    rfl
  have hs2 : M.submatrix (3:Fin 6).succAbove (2:Fin 6).succAbove=pfaffianSectionMinor10 A B := by
    unfold M pfaffianSectionMinor11 pfaffianSectionMinor10
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,9,11,12] : Fin 6→Fin 15) ∘ (3:Fin 6).succAbove=![2,4,8,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![1,5,7,9,11,12] : Fin 6→Fin 15) ∘ (2:Fin 6).succAbove=![1,5,9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht2 : T 2=(-1:R)^5*(1)*(pfaffianSectionMinor10 A B).det := by
    unfold T
    rw [hs2]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht0,pfaffianSectionMinor8_det,ht2,pfaffianSectionMinor10_det]
  ring

end SelmerRank
