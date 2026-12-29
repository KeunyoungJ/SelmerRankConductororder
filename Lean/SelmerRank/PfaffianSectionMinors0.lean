import SelmerRank.PfaffianSectionDiscriminantTable

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def pfaffianSectionMinor0 (A B : R) : Matrix (Fin 1) (Fin 1) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![4] ![12]

theorem pfaffianSectionMinor0_det (A B : R) : (pfaffianSectionMinor0 A B).det=1 := by
  rw [Matrix.det_fin_one]
  rfl


def pfaffianSectionMinor1 (A B : R) : Matrix (Fin 2) (Fin 2) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![4,12] ![5,12]

theorem pfaffianSectionMinor1_det (A B : R) : (pfaffianSectionMinor1 A B).det=-A := by
  let M := pfaffianSectionMinor1 A B
  let T (j : Fin 2) : R := (-1:R)^((1:Fin 2).val+j.val)*M (1:Fin 2) j*(M.submatrix (1:Fin 2).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 1]
  change (∑ j,T j)=-A
  let J : Finset (Fin 2) := {0}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (1:Fin 2) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs0 : M.submatrix (1:Fin 2).succAbove (0:Fin 2).succAbove=pfaffianSectionMinor0 A B := by
    unfold M pfaffianSectionMinor1 pfaffianSectionMinor0
    rw [Matrix.submatrix_submatrix]
    have hr : (![4,12] : Fin 2→Fin 15) ∘ (1:Fin 2).succAbove=![4] := by
      funext i
      fin_cases i; rfl
    have hc : (![5,12] : Fin 2→Fin 15) ∘ (0:Fin 2).succAbove=![12] := by
      funext j
      fin_cases j; rfl
    rw [hr,hc]
  have ht0 : T 0=(-1:R)^1*(A)*(pfaffianSectionMinor0 A B).det := by
    unfold T
    rw [hs0]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht0,pfaffianSectionMinor0_det]
  ring


def pfaffianSectionMinor2 (A B : R) : Matrix (Fin 1) (Fin 1) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![12] ![11]

theorem pfaffianSectionMinor2_det (A B : R) : (pfaffianSectionMinor2 A B).det=1 := by
  rw [Matrix.det_fin_one]
  rfl


def pfaffianSectionMinor3 (A B : R) : Matrix (Fin 1) (Fin 1) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![12] ![5]

theorem pfaffianSectionMinor3_det (A B : R) : (pfaffianSectionMinor3 A B).det=A := by
  rw [Matrix.det_fin_one]
  rfl


def pfaffianSectionMinor4 (A B : R) : Matrix (Fin 2) (Fin 2) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![4,12] ![5,11]

theorem pfaffianSectionMinor4_det (A B : R) : (pfaffianSectionMinor4 A B).det=2*A := by
  let M := pfaffianSectionMinor4 A B
  let T (j : Fin 2) : R := (-1:R)^((0:Fin 2).val+j.val)*M (0:Fin 2) j*(M.submatrix (0:Fin 2).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 0]
  change (∑ j,T j)=2*A
  let J : Finset (Fin 2) := {0,1}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (0:Fin 2) j=0 := by
      fin_cases j <;> exact (hj (by decide)).elim
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs0 : M.submatrix (0:Fin 2).succAbove (0:Fin 2).succAbove=pfaffianSectionMinor2 A B := by
    unfold M pfaffianSectionMinor4 pfaffianSectionMinor2
    rw [Matrix.submatrix_submatrix]
    have hr : (![4,12] : Fin 2→Fin 15) ∘ (0:Fin 2).succAbove=![12] := by
      funext i
      fin_cases i; rfl
    have hc : (![5,11] : Fin 2→Fin 15) ∘ (0:Fin 2).succAbove=![11] := by
      funext j
      fin_cases j; rfl
    rw [hr,hc]
  have ht0 : T 0=(-1:R)^0*(A)*(pfaffianSectionMinor2 A B).det := by
    unfold T
    rw [hs0]
    rfl
  have hs1 : M.submatrix (0:Fin 2).succAbove (1:Fin 2).succAbove=pfaffianSectionMinor3 A B := by
    unfold M pfaffianSectionMinor4 pfaffianSectionMinor3
    rw [Matrix.submatrix_submatrix]
    have hr : (![4,12] : Fin 2→Fin 15) ∘ (0:Fin 2).succAbove=![12] := by
      funext i
      fin_cases i; rfl
    have hc : (![5,11] : Fin 2→Fin 15) ∘ (1:Fin 2).succAbove=![5] := by
      funext j
      fin_cases j; rfl
    rw [hr,hc]
  have ht1 : T 1=(-1:R)^1*(-1)*(pfaffianSectionMinor3 A B).det := by
    unfold T
    rw [hs1]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht0,pfaffianSectionMinor2_det,ht1,pfaffianSectionMinor3_det]
  ring


def pfaffianSectionMinor5 (A B : R) : Matrix (Fin 3) (Fin 3) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![4,11,12] ![5,11,12]

theorem pfaffianSectionMinor5_det (A B : R) : (pfaffianSectionMinor5 A B).det=-5*A := by
  let M := pfaffianSectionMinor5 A B
  let T (j : Fin 3) : R := (-1:R)^((1:Fin 3).val+j.val)*M (1:Fin 3) j*(M.submatrix (1:Fin 3).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 1]
  change (∑ j,T j)=-5*A
  let J : Finset (Fin 3) := {1,2}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (1:Fin 3) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs1 : M.submatrix (1:Fin 3).succAbove (1:Fin 3).succAbove=pfaffianSectionMinor1 A B := by
    unfold M pfaffianSectionMinor5 pfaffianSectionMinor1
    rw [Matrix.submatrix_submatrix]
    have hr : (![4,11,12] : Fin 3→Fin 15) ∘ (1:Fin 3).succAbove=![4,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![5,11,12] : Fin 3→Fin 15) ∘ (1:Fin 3).succAbove=![5,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht1 : T 1=(-1:R)^2*(1)*(pfaffianSectionMinor1 A B).det := by
    unfold T
    rw [hs1]
    rfl
  have hs2 : M.submatrix (1:Fin 3).succAbove (2:Fin 3).succAbove=pfaffianSectionMinor4 A B := by
    unfold M pfaffianSectionMinor5 pfaffianSectionMinor4
    rw [Matrix.submatrix_submatrix]
    have hr : (![4,11,12] : Fin 3→Fin 15) ∘ (1:Fin 3).succAbove=![4,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![5,11,12] : Fin 3→Fin 15) ∘ (2:Fin 3).succAbove=![5,11] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht2 : T 2=(-1:R)^3*(2)*(pfaffianSectionMinor4 A B).det := by
    unfold T
    rw [hs2]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht1,pfaffianSectionMinor1_det,ht2,pfaffianSectionMinor4_det]
  ring

end SelmerRank
