import SelmerRank.PfaffianSectionMinors7

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def pfaffianSectionMinor48 (A B : R) : Matrix (Fin 12) (Fin 12) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![0,1,2,3,4,6,7,8,9,10,11,12] ![0,1,3,4,5,6,7,8,9,10,11,12]

theorem pfaffianSectionMinor48_det (A B : R) : (pfaffianSectionMinor48 A B).det=512*A^3+3456*B^2 := by
  let M := pfaffianSectionMinor48 A B
  let T (j : Fin 12) : R := (-1:R)^((0:Fin 12).val+j.val)*M (0:Fin 12) j*(M.submatrix (0:Fin 12).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 0]
  change (∑ j,T j)=512*A^3+3456*B^2
  let J : Finset (Fin 12) := {2,4}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (0:Fin 12) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs2 : M.submatrix (0:Fin 12).succAbove (2:Fin 12).succAbove=pfaffianSectionMinor30 A B := by
    unfold M pfaffianSectionMinor48 pfaffianSectionMinor30
    rw [Matrix.submatrix_submatrix]
    have hr : (![0,1,2,3,4,6,7,8,9,10,11,12] : Fin 12→Fin 15) ∘ (0:Fin 12).succAbove=![1,2,3,4,6,7,8,9,10,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,3,4,5,6,7,8,9,10,11,12] : Fin 12→Fin 15) ∘ (2:Fin 12).succAbove=![0,1,4,5,6,7,8,9,10,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht2 : T 2=(-1:R)^2*(1)*(pfaffianSectionMinor30 A B).det := by
    unfold T
    rw [hs2]
    rfl
  have hs4 : M.submatrix (0:Fin 12).succAbove (4:Fin 12).succAbove=pfaffianSectionMinor47 A B := by
    unfold M pfaffianSectionMinor48 pfaffianSectionMinor47
    rw [Matrix.submatrix_submatrix]
    have hr : (![0,1,2,3,4,6,7,8,9,10,11,12] : Fin 12→Fin 15) ∘ (0:Fin 12).succAbove=![1,2,3,4,6,7,8,9,10,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,3,4,5,6,7,8,9,10,11,12] : Fin 12→Fin 15) ∘ (4:Fin 12).succAbove=![0,1,3,4,6,7,8,9,10,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht4 : T 4=(-1:R)^4*(-1)*(pfaffianSectionMinor47 A B).det := by
    unfold T
    rw [hs4]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht2,pfaffianSectionMinor30_det,ht4,pfaffianSectionMinor47_det]
  ring


def pfaffianSectionMinor49 (A B : R) : Matrix (Fin 13) (Fin 13) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![0,1,2,3,4,6,7,8,9,10,11,12,14] ![0,1,3,4,5,6,7,8,9,10,11,12,14]

theorem pfaffianSectionMinor49_det (A B : R) : (pfaffianSectionMinor49 A B).det=512*A^3+3456*B^2 := by
  let M := pfaffianSectionMinor49 A B
  let T (i : Fin 13) : R := (-1:R)^(i.val+(12:Fin 13).val)*M i (12:Fin 13)*(M.submatrix i.succAbove (12:Fin 13).succAbove).det
  rw [Matrix.det_succ_column M 12]
  change (∑ i,T i)=512*A^3+3456*B^2
  let J : Finset (Fin 13) := {12}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M j (12:Fin 13)=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs12 : M.submatrix (12:Fin 13).succAbove (12:Fin 13).succAbove=pfaffianSectionMinor48 A B := by
    unfold M pfaffianSectionMinor49 pfaffianSectionMinor48
    rw [Matrix.submatrix_submatrix]
    have hr : (![0,1,2,3,4,6,7,8,9,10,11,12,14] : Fin 13→Fin 15) ∘ (12:Fin 13).succAbove=![0,1,2,3,4,6,7,8,9,10,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,3,4,5,6,7,8,9,10,11,12,14] : Fin 13→Fin 15) ∘ (12:Fin 13).succAbove=![0,1,3,4,5,6,7,8,9,10,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht12 : T 12=(-1:R)^24*(1)*(pfaffianSectionMinor48 A B).det := by
    unfold T
    rw [hs12]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht12,pfaffianSectionMinor48_det]
  ring


def pfaffianSectionMinor50 (A B : R) : Matrix (Fin 14) (Fin 14) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![0,1,2,3,4,6,7,8,9,10,11,12,13,14] ![0,1,3,4,5,6,7,8,9,10,11,12,13,14]

theorem pfaffianSectionMinor50_det (A B : R) : (pfaffianSectionMinor50 A B).det=1024*A^3+6912*B^2 := by
  let M := pfaffianSectionMinor50 A B
  let T (i : Fin 14) : R := (-1:R)^(i.val+(12:Fin 14).val)*M i (12:Fin 14)*(M.submatrix i.succAbove (12:Fin 14).succAbove).det
  rw [Matrix.det_succ_column M 12]
  change (∑ i,T i)=1024*A^3+6912*B^2
  let J : Finset (Fin 14) := {12}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M j (12:Fin 14)=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs12 : M.submatrix (12:Fin 14).succAbove (12:Fin 14).succAbove=pfaffianSectionMinor49 A B := by
    unfold M pfaffianSectionMinor50 pfaffianSectionMinor49
    rw [Matrix.submatrix_submatrix]
    have hr : (![0,1,2,3,4,6,7,8,9,10,11,12,13,14] : Fin 14→Fin 15) ∘ (12:Fin 14).succAbove=![0,1,2,3,4,6,7,8,9,10,11,12,14] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,3,4,5,6,7,8,9,10,11,12,13,14] : Fin 14→Fin 15) ∘ (12:Fin 14).succAbove=![0,1,3,4,5,6,7,8,9,10,11,12,14] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht12 : T 12=(-1:R)^24*(2)*(pfaffianSectionMinor49 A B).det := by
    unfold T
    rw [hs12]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht12,pfaffianSectionMinor49_det]
  ring


def pfaffianSectionMinor51 (A B : R) : Matrix (Fin 15) (Fin 15) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]

theorem pfaffianSectionMinor51_det (A B : R) : (pfaffianSectionMinor51 A B).det=-2048*A^3-13824*B^2 := by
  let M := pfaffianSectionMinor51 A B
  let T (j : Fin 15) : R := (-1:R)^((5:Fin 15).val+j.val)*M (5:Fin 15) j*(M.submatrix (5:Fin 15).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 5]
  change (∑ j,T j)=-2048*A^3-13824*B^2
  let J : Finset (Fin 15) := {2}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (5:Fin 15) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs2 : M.submatrix (5:Fin 15).succAbove (2:Fin 15).succAbove=pfaffianSectionMinor50 A B := by
    unfold M pfaffianSectionMinor51 pfaffianSectionMinor50
    rw [Matrix.submatrix_submatrix]
    have hr : (![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : Fin 15→Fin 15) ∘ (5:Fin 15).succAbove=![0,1,2,3,4,6,7,8,9,10,11,12,13,14] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : Fin 15→Fin 15) ∘ (2:Fin 15).succAbove=![0,1,3,4,5,6,7,8,9,10,11,12,13,14] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht2 : T 2=(-1:R)^7*(2)*(pfaffianSectionMinor50 A B).det := by
    unfold T
    rw [hs2]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht2,pfaffianSectionMinor50_det]
  ring

end SelmerRank
