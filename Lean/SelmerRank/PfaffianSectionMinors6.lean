import SelmerRank.PfaffianSectionMinors5

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def pfaffianSectionMinor36 (A B : R) : Matrix (Fin 4) (Fin 4) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,4,8,11] ![7,9,11,12]

theorem pfaffianSectionMinor36_det (A B : R) : (pfaffianSectionMinor36 A B).det=-15 := by
  let M := pfaffianSectionMinor36 A B
  let T (j : Fin 4) : R := (-1:R)^((0:Fin 4).val+j.val)*M (0:Fin 4) j*(M.submatrix (0:Fin 4).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 0]
  change (∑ j,T j)=-15
  let J : Finset (Fin 4) := {0,1}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (0:Fin 4) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs0 : M.submatrix (0:Fin 4).succAbove (0:Fin 4).succAbove=pfaffianSectionMinor34 A B := by
    unfold M pfaffianSectionMinor36 pfaffianSectionMinor34
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,11] : Fin 4→Fin 15) ∘ (0:Fin 4).succAbove=![4,8,11] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![7,9,11,12] : Fin 4→Fin 15) ∘ (0:Fin 4).succAbove=![9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht0 : T 0=(-1:R)^0*(-1)*(pfaffianSectionMinor34 A B).det := by
    unfold T
    rw [hs0]
    rfl
  have hs1 : M.submatrix (0:Fin 4).succAbove (1:Fin 4).succAbove=pfaffianSectionMinor35 A B := by
    unfold M pfaffianSectionMinor36 pfaffianSectionMinor35
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,11] : Fin 4→Fin 15) ∘ (0:Fin 4).succAbove=![4,8,11] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![7,9,11,12] : Fin 4→Fin 15) ∘ (1:Fin 4).succAbove=![7,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht1 : T 1=(-1:R)^1*(1)*(pfaffianSectionMinor35 A B).det := by
    unfold T
    rw [hs1]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht0,pfaffianSectionMinor34_det,ht1,pfaffianSectionMinor35_det]
  ring


def pfaffianSectionMinor37 (A B : R) : Matrix (Fin 3) (Fin 3) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![4,8,11] ![1,11,12]

theorem pfaffianSectionMinor37_det (A B : R) : (pfaffianSectionMinor37 A B).det=6*A := by
  let M := pfaffianSectionMinor37 A B
  let T (j : Fin 3) : R := (-1:R)^((1:Fin 3).val+j.val)*M (1:Fin 3) j*(M.submatrix (1:Fin 3).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 1]
  change (∑ j,T j)=6*A
  let J : Finset (Fin 3) := {0}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (1:Fin 3) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs0 : M.submatrix (1:Fin 3).succAbove (0:Fin 3).succAbove=pfaffianSectionMinor33 A B := by
    unfold M pfaffianSectionMinor37 pfaffianSectionMinor33
    rw [Matrix.submatrix_submatrix]
    have hr : (![4,8,11] : Fin 3→Fin 15) ∘ (1:Fin 3).succAbove=![4,11] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![1,11,12] : Fin 3→Fin 15) ∘ (0:Fin 3).succAbove=![11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht0 : T 0=(-1:R)^1*(2*A)*(pfaffianSectionMinor33 A B).det := by
    unfold T
    rw [hs0]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht0,pfaffianSectionMinor33_det]
  ring


def pfaffianSectionMinor38 (A B : R) : Matrix (Fin 4) (Fin 4) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,4,8,11] ![1,9,11,12]

theorem pfaffianSectionMinor38_det (A B : R) : (pfaffianSectionMinor38 A B).det=-9*A := by
  let M := pfaffianSectionMinor38 A B
  let T (j : Fin 4) : R := (-1:R)^((0:Fin 4).val+j.val)*M (0:Fin 4) j*(M.submatrix (0:Fin 4).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 0]
  change (∑ j,T j)=-9*A
  let J : Finset (Fin 4) := {0,1}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (0:Fin 4) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs0 : M.submatrix (0:Fin 4).succAbove (0:Fin 4).succAbove=pfaffianSectionMinor34 A B := by
    unfold M pfaffianSectionMinor38 pfaffianSectionMinor34
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,11] : Fin 4→Fin 15) ∘ (0:Fin 4).succAbove=![4,8,11] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![1,9,11,12] : Fin 4→Fin 15) ∘ (0:Fin 4).succAbove=![9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht0 : T 0=(-1:R)^0*(-A)*(pfaffianSectionMinor34 A B).det := by
    unfold T
    rw [hs0]
    rfl
  have hs1 : M.submatrix (0:Fin 4).succAbove (1:Fin 4).succAbove=pfaffianSectionMinor37 A B := by
    unfold M pfaffianSectionMinor38 pfaffianSectionMinor37
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,11] : Fin 4→Fin 15) ∘ (0:Fin 4).succAbove=![4,8,11] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![1,9,11,12] : Fin 4→Fin 15) ∘ (1:Fin 4).succAbove=![1,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht1 : T 1=(-1:R)^1*(1)*(pfaffianSectionMinor37 A B).det := by
    unfold T
    rw [hs1]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht0,pfaffianSectionMinor34_det,ht1,pfaffianSectionMinor37_det]
  ring


def pfaffianSectionMinor39 (A B : R) : Matrix (Fin 5) (Fin 5) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,4,8,9,11] ![1,7,9,11,12]

theorem pfaffianSectionMinor39_det (A B : R) : (pfaffianSectionMinor39 A B).det=-24*A := by
  let M := pfaffianSectionMinor39 A B
  let T (j : Fin 5) : R := (-1:R)^((3:Fin 5).val+j.val)*M (3:Fin 5) j*(M.submatrix (3:Fin 5).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 3]
  change (∑ j,T j)=-24*A
  let J : Finset (Fin 5) := {0,1}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (3:Fin 5) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs0 : M.submatrix (3:Fin 5).succAbove (0:Fin 5).succAbove=pfaffianSectionMinor36 A B := by
    unfold M pfaffianSectionMinor39 pfaffianSectionMinor36
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,9,11] : Fin 5→Fin 15) ∘ (3:Fin 5).succAbove=![2,4,8,11] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![1,7,9,11,12] : Fin 5→Fin 15) ∘ (0:Fin 5).succAbove=![7,9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht0 : T 0=(-1:R)^3*(-A)*(pfaffianSectionMinor36 A B).det := by
    unfold T
    rw [hs0]
    rfl
  have hs1 : M.submatrix (3:Fin 5).succAbove (1:Fin 5).succAbove=pfaffianSectionMinor38 A B := by
    unfold M pfaffianSectionMinor39 pfaffianSectionMinor38
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,9,11] : Fin 5→Fin 15) ∘ (3:Fin 5).succAbove=![2,4,8,11] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![1,7,9,11,12] : Fin 5→Fin 15) ∘ (1:Fin 5).succAbove=![1,9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht1 : T 1=(-1:R)^4*(1)*(pfaffianSectionMinor38 A B).det := by
    unfold T
    rw [hs1]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht0,pfaffianSectionMinor36_det,ht1,pfaffianSectionMinor38_det]
  ring


def pfaffianSectionMinor40 (A B : R) : Matrix (Fin 6) (Fin 6) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,4,8,9,11,12] ![1,3,7,9,11,12]

theorem pfaffianSectionMinor40_det (A B : R) : (pfaffianSectionMinor40 A B).det=-24*A^2 := by
  let M := pfaffianSectionMinor40 A B
  let T (i : Fin 6) : R := (-1:R)^(i.val+(1:Fin 6).val)*M i (1:Fin 6)*(M.submatrix i.succAbove (1:Fin 6).succAbove).det
  rw [Matrix.det_succ_column M 1]
  change (∑ i,T i)=-24*A^2
  let J : Finset (Fin 6) := {5}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M j (1:Fin 6)=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs5 : M.submatrix (5:Fin 6).succAbove (1:Fin 6).succAbove=pfaffianSectionMinor39 A B := by
    unfold M pfaffianSectionMinor40 pfaffianSectionMinor39
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,8,9,11,12] : Fin 6→Fin 15) ∘ (5:Fin 6).succAbove=![2,4,8,9,11] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![1,3,7,9,11,12] : Fin 6→Fin 15) ∘ (1:Fin 6).succAbove=![1,7,9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht5 : T 5=(-1:R)^6*(A)*(pfaffianSectionMinor39 A B).det := by
    unfold T
    rw [hs5]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht5,pfaffianSectionMinor39_det]
  ring


def pfaffianSectionMinor41 (A B : R) : Matrix (Fin 7) (Fin 7) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,4,6,8,9,11,12] ![0,1,3,7,9,11,12]

theorem pfaffianSectionMinor41_det (A B : R) : (pfaffianSectionMinor41 A B).det=-24*A^3-144*B^2 := by
  let M := pfaffianSectionMinor41 A B
  let T (j : Fin 7) : R := (-1:R)^((2:Fin 7).val+j.val)*M (2:Fin 7) j*(M.submatrix (2:Fin 7).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 2]
  change (∑ j,T j)=-24*A^3-144*B^2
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
  have hs0 : M.submatrix (2:Fin 7).succAbove (0:Fin 7).succAbove=pfaffianSectionMinor40 A B := by
    unfold M pfaffianSectionMinor41 pfaffianSectionMinor40
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,6,8,9,11,12] : Fin 7→Fin 15) ∘ (2:Fin 7).succAbove=![2,4,8,9,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,3,7,9,11,12] : Fin 7→Fin 15) ∘ (0:Fin 7).succAbove=![1,3,7,9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht0 : T 0=(-1:R)^2*(A)*(pfaffianSectionMinor40 A B).det := by
    unfold T
    rw [hs0]
    rfl
  have hs2 : M.submatrix (2:Fin 7).succAbove (2:Fin 7).succAbove=pfaffianSectionMinor23 A B := by
    unfold M pfaffianSectionMinor41 pfaffianSectionMinor23
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,4,6,8,9,11,12] : Fin 7→Fin 15) ∘ (2:Fin 7).succAbove=![2,4,8,9,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,3,7,9,11,12] : Fin 7→Fin 15) ∘ (2:Fin 7).succAbove=![0,1,7,9,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht2 : T 2=(-1:R)^4*(1)*(pfaffianSectionMinor23 A B).det := by
    unfold T
    rw [hs2]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht0,pfaffianSectionMinor40_det,ht2,pfaffianSectionMinor23_det]
  ring

end SelmerRank
