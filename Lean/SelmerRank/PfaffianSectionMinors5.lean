import SelmerRank.PfaffianSectionMinors4

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def pfaffianSectionMinor30 (A B : R) : Matrix (Fin 11) (Fin 11) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![1,2,3,4,6,7,8,9,10,11,12] ![0,1,4,5,6,7,8,9,10,11,12]

theorem pfaffianSectionMinor30_det (A B : R) : (pfaffianSectionMinor30 A B).det=320*A^3+2304*B^2 := by
  let M := pfaffianSectionMinor30 A B
  let T (j : Fin 11) : R := (-1:R)^((0:Fin 11).val+j.val)*M (0:Fin 11) j*(M.submatrix (0:Fin 11).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 0]
  change (∑ j,T j)=320*A^3+2304*B^2
  let J : Finset (Fin 11) := {2,4}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (0:Fin 11) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs2 : M.submatrix (0:Fin 11).succAbove (2:Fin 11).succAbove=pfaffianSectionMinor28 A B := by
    unfold M pfaffianSectionMinor30 pfaffianSectionMinor28
    rw [Matrix.submatrix_submatrix]
    have hr : (![1,2,3,4,6,7,8,9,10,11,12] : Fin 11→Fin 15) ∘ (0:Fin 11).succAbove=![2,3,4,6,7,8,9,10,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,4,5,6,7,8,9,10,11,12] : Fin 11→Fin 15) ∘ (2:Fin 11).succAbove=![0,1,5,6,7,8,9,10,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht2 : T 2=(-1:R)^2*(-1)*(pfaffianSectionMinor28 A B).det := by
    unfold T
    rw [hs2]
    rfl
  have hs4 : M.submatrix (0:Fin 11).succAbove (4:Fin 11).succAbove=pfaffianSectionMinor29 A B := by
    unfold M pfaffianSectionMinor30 pfaffianSectionMinor29
    rw [Matrix.submatrix_submatrix]
    have hr : (![1,2,3,4,6,7,8,9,10,11,12] : Fin 11→Fin 15) ∘ (0:Fin 11).succAbove=![2,3,4,6,7,8,9,10,11,12] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,1,4,5,6,7,8,9,10,11,12] : Fin 11→Fin 15) ∘ (4:Fin 11).succAbove=![0,1,4,5,7,8,9,10,11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht4 : T 4=(-1:R)^4*(1)*(pfaffianSectionMinor29 A B).det := by
    unfold T
    rw [hs4]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht2,pfaffianSectionMinor28_det,ht4,pfaffianSectionMinor29_det]
  ring


def pfaffianSectionMinor31 (A B : R) : Matrix (Fin 1) (Fin 1) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![11] ![12]

theorem pfaffianSectionMinor31_det (A B : R) : (pfaffianSectionMinor31 A B).det=2 := by
  rw [Matrix.det_fin_one]
  rfl


def pfaffianSectionMinor32 (A B : R) : Matrix (Fin 1) (Fin 1) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![11] ![11]

theorem pfaffianSectionMinor32_det (A B : R) : (pfaffianSectionMinor32 A B).det=1 := by
  rw [Matrix.det_fin_one]
  rfl


def pfaffianSectionMinor33 (A B : R) : Matrix (Fin 2) (Fin 2) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![4,11] ![11,12]

theorem pfaffianSectionMinor33_det (A B : R) : (pfaffianSectionMinor33 A B).det=-3 := by
  let M := pfaffianSectionMinor33 A B
  let T (j : Fin 2) : R := (-1:R)^((0:Fin 2).val+j.val)*M (0:Fin 2) j*(M.submatrix (0:Fin 2).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 0]
  change (∑ j,T j)=-3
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
  have hs0 : M.submatrix (0:Fin 2).succAbove (0:Fin 2).succAbove=pfaffianSectionMinor31 A B := by
    unfold M pfaffianSectionMinor33 pfaffianSectionMinor31
    rw [Matrix.submatrix_submatrix]
    have hr : (![4,11] : Fin 2→Fin 15) ∘ (0:Fin 2).succAbove=![11] := by
      funext i
      fin_cases i; rfl
    have hc : (![11,12] : Fin 2→Fin 15) ∘ (0:Fin 2).succAbove=![12] := by
      funext j
      fin_cases j; rfl
    rw [hr,hc]
  have ht0 : T 0=(-1:R)^0*(-1)*(pfaffianSectionMinor31 A B).det := by
    unfold T
    rw [hs0]
    rfl
  have hs1 : M.submatrix (0:Fin 2).succAbove (1:Fin 2).succAbove=pfaffianSectionMinor32 A B := by
    unfold M pfaffianSectionMinor33 pfaffianSectionMinor32
    rw [Matrix.submatrix_submatrix]
    have hr : (![4,11] : Fin 2→Fin 15) ∘ (0:Fin 2).succAbove=![11] := by
      funext i
      fin_cases i; rfl
    have hc : (![11,12] : Fin 2→Fin 15) ∘ (1:Fin 2).succAbove=![11] := by
      funext j
      fin_cases j; rfl
    rw [hr,hc]
  have ht1 : T 1=(-1:R)^1*(1)*(pfaffianSectionMinor32 A B).det := by
    unfold T
    rw [hs1]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht0,pfaffianSectionMinor31_det,ht1,pfaffianSectionMinor32_det]
  ring


def pfaffianSectionMinor34 (A B : R) : Matrix (Fin 3) (Fin 3) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![4,8,11] ![9,11,12]

theorem pfaffianSectionMinor34_det (A B : R) : (pfaffianSectionMinor34 A B).det=3 := by
  let M := pfaffianSectionMinor34 A B
  let T (j : Fin 3) : R := (-1:R)^((1:Fin 3).val+j.val)*M (1:Fin 3) j*(M.submatrix (1:Fin 3).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 1]
  change (∑ j,T j)=3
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
    unfold M pfaffianSectionMinor34 pfaffianSectionMinor33
    rw [Matrix.submatrix_submatrix]
    have hr : (![4,8,11] : Fin 3→Fin 15) ∘ (1:Fin 3).succAbove=![4,11] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![9,11,12] : Fin 3→Fin 15) ∘ (0:Fin 3).succAbove=![11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht0 : T 0=(-1:R)^1*(1)*(pfaffianSectionMinor33 A B).det := by
    unfold T
    rw [hs0]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht0,pfaffianSectionMinor33_det]
  ring


def pfaffianSectionMinor35 (A B : R) : Matrix (Fin 3) (Fin 3) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![4,8,11] ![7,11,12]

theorem pfaffianSectionMinor35_det (A B : R) : (pfaffianSectionMinor35 A B).det=12 := by
  let M := pfaffianSectionMinor35 A B
  let T (j : Fin 3) : R := (-1:R)^((1:Fin 3).val+j.val)*M (1:Fin 3) j*(M.submatrix (1:Fin 3).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 1]
  change (∑ j,T j)=12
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
    unfold M pfaffianSectionMinor35 pfaffianSectionMinor33
    rw [Matrix.submatrix_submatrix]
    have hr : (![4,8,11] : Fin 3→Fin 15) ∘ (1:Fin 3).succAbove=![4,11] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![7,11,12] : Fin 3→Fin 15) ∘ (0:Fin 3).succAbove=![11,12] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht0 : T 0=(-1:R)^1*(4)*(pfaffianSectionMinor33 A B).det := by
    unfold T
    rw [hs0]
    rfl
  simp (disch := decide) only [J,Finset.sum_singleton,ht0,pfaffianSectionMinor33_det]
  ring

end SelmerRank
