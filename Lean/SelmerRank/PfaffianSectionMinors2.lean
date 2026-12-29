import SelmerRank.PfaffianSectionMinors1

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def pfaffianSectionMinor12 (A B : R) : Matrix (Fin 1) (Fin 1) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![8] ![9]

theorem pfaffianSectionMinor12_det (A B : R) : (pfaffianSectionMinor12 A B).det=1 := by
  rw [Matrix.det_fin_one]
  rfl


def pfaffianSectionMinor13 (A B : R) : Matrix (Fin 1) (Fin 1) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![8] ![7]

theorem pfaffianSectionMinor13_det (A B : R) : (pfaffianSectionMinor13 A B).det=4 := by
  rw [Matrix.det_fin_one]
  rfl


def pfaffianSectionMinor14 (A B : R) : Matrix (Fin 2) (Fin 2) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,8] ![7,9]

theorem pfaffianSectionMinor14_det (A B : R) : (pfaffianSectionMinor14 A B).det=-5 := by
  let M := pfaffianSectionMinor14 A B
  let T (j : Fin 2) : R := (-1:R)^((0:Fin 2).val+j.val)*M (0:Fin 2) j*(M.submatrix (0:Fin 2).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 0]
  change (∑ j,T j)=-5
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
  have hs0 : M.submatrix (0:Fin 2).succAbove (0:Fin 2).succAbove=pfaffianSectionMinor12 A B := by
    unfold M pfaffianSectionMinor14 pfaffianSectionMinor12
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,8] : Fin 2→Fin 15) ∘ (0:Fin 2).succAbove=![8] := by
      funext i
      fin_cases i; rfl
    have hc : (![7,9] : Fin 2→Fin 15) ∘ (0:Fin 2).succAbove=![9] := by
      funext j
      fin_cases j; rfl
    rw [hr,hc]
  have ht0 : T 0=(-1:R)^0*(-1)*(pfaffianSectionMinor12 A B).det := by
    unfold T
    rw [hs0]
    rfl
  have hs1 : M.submatrix (0:Fin 2).succAbove (1:Fin 2).succAbove=pfaffianSectionMinor13 A B := by
    unfold M pfaffianSectionMinor14 pfaffianSectionMinor13
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,8] : Fin 2→Fin 15) ∘ (0:Fin 2).succAbove=![8] := by
      funext i
      fin_cases i; rfl
    have hc : (![7,9] : Fin 2→Fin 15) ∘ (1:Fin 2).succAbove=![7] := by
      funext j
      fin_cases j; rfl
    rw [hr,hc]
  have ht1 : T 1=(-1:R)^1*(1)*(pfaffianSectionMinor13 A B).det := by
    unfold T
    rw [hs1]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht0,pfaffianSectionMinor12_det,ht1,pfaffianSectionMinor13_det]
  ring


def pfaffianSectionMinor15 (A B : R) : Matrix (Fin 1) (Fin 1) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![8] ![0]

theorem pfaffianSectionMinor15_det (A B : R) : (pfaffianSectionMinor15 A B).det=B := by
  rw [Matrix.det_fin_one]
  rfl


def pfaffianSectionMinor16 (A B : R) : Matrix (Fin 2) (Fin 2) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,8] ![0,9]

theorem pfaffianSectionMinor16_det (A B : R) : (pfaffianSectionMinor16 A B).det=-2*B := by
  let M := pfaffianSectionMinor16 A B
  let T (j : Fin 2) : R := (-1:R)^((0:Fin 2).val+j.val)*M (0:Fin 2) j*(M.submatrix (0:Fin 2).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 0]
  change (∑ j,T j)=-2*B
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
  have hs0 : M.submatrix (0:Fin 2).succAbove (0:Fin 2).succAbove=pfaffianSectionMinor12 A B := by
    unfold M pfaffianSectionMinor16 pfaffianSectionMinor12
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,8] : Fin 2→Fin 15) ∘ (0:Fin 2).succAbove=![8] := by
      funext i
      fin_cases i; rfl
    have hc : (![0,9] : Fin 2→Fin 15) ∘ (0:Fin 2).succAbove=![9] := by
      funext j
      fin_cases j; rfl
    rw [hr,hc]
  have ht0 : T 0=(-1:R)^0*(-B)*(pfaffianSectionMinor12 A B).det := by
    unfold T
    rw [hs0]
    rfl
  have hs1 : M.submatrix (0:Fin 2).succAbove (1:Fin 2).succAbove=pfaffianSectionMinor15 A B := by
    unfold M pfaffianSectionMinor16 pfaffianSectionMinor15
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,8] : Fin 2→Fin 15) ∘ (0:Fin 2).succAbove=![8] := by
      funext i
      fin_cases i; rfl
    have hc : (![0,9] : Fin 2→Fin 15) ∘ (1:Fin 2).succAbove=![0] := by
      funext j
      fin_cases j; rfl
    rw [hr,hc]
  have ht1 : T 1=(-1:R)^1*(1)*(pfaffianSectionMinor15 A B).det := by
    unfold T
    rw [hs1]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht0,pfaffianSectionMinor12_det,ht1,pfaffianSectionMinor15_det]
  ring


def pfaffianSectionMinor17 (A B : R) : Matrix (Fin 3) (Fin 3) R :=
  (pfaffianSectionMatrixTable A B).submatrix ![2,8,9] ![0,7,9]

theorem pfaffianSectionMinor17_det (A B : R) : (pfaffianSectionMinor17 A B).det=12*B := by
  let M := pfaffianSectionMinor17 A B
  let T (j : Fin 3) : R := (-1:R)^((2:Fin 3).val+j.val)*M (2:Fin 3) j*(M.submatrix (2:Fin 3).succAbove j.succAbove).det
  rw [Matrix.det_succ_row M 2]
  change (∑ j,T j)=12*B
  let J : Finset (Fin 3) := {0,1}
  have hsum : (∑ j,T j)=∑ j∈J,T j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : M (2:Fin 3) j=0 := by
      fin_cases j <;> first | exact (hj (by decide)).elim | rfl
    unfold T
    rw [hz,mul_zero,zero_mul]
  rw [hsum]
  have hs0 : M.submatrix (2:Fin 3).succAbove (0:Fin 3).succAbove=pfaffianSectionMinor14 A B := by
    unfold M pfaffianSectionMinor17 pfaffianSectionMinor14
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,8,9] : Fin 3→Fin 15) ∘ (2:Fin 3).succAbove=![2,8] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,7,9] : Fin 3→Fin 15) ∘ (0:Fin 3).succAbove=![7,9] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht0 : T 0=(-1:R)^2*(-2*B)*(pfaffianSectionMinor14 A B).det := by
    unfold T
    rw [hs0]
    rfl
  have hs1 : M.submatrix (2:Fin 3).succAbove (1:Fin 3).succAbove=pfaffianSectionMinor16 A B := by
    unfold M pfaffianSectionMinor17 pfaffianSectionMinor16
    rw [Matrix.submatrix_submatrix]
    have hr : (![2,8,9] : Fin 3→Fin 15) ∘ (2:Fin 3).succAbove=![2,8] := by
      funext i
      fin_cases i <;> rfl
    have hc : (![0,7,9] : Fin 3→Fin 15) ∘ (1:Fin 3).succAbove=![0,9] := by
      funext j
      fin_cases j <;> rfl
    rw [hr,hc]
  have ht1 : T 1=(-1:R)^3*(1)*(pfaffianSectionMinor16 A B).det := by
    unfold T
    rw [hs1]
    rfl
  simp (disch := decide) only [J,Finset.sum_insert,Finset.sum_singleton,ht0,pfaffianSectionMinor14_det,ht1,pfaffianSectionMinor16_det]
  ring

end SelmerRank
