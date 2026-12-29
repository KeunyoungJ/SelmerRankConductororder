import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Matrix.PEquiv

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix
open scoped Classical

namespace SelmerRank
variable {s : ℕ}

abbrev SLChartIndex (s : ℕ) :=
  {p : Fin (s+1)×Fin (s+1) // p.1≠p.2} ⊕ {i : Fin (s+1) // i≠0}

variable {R : Type} [CommRing R]

/-- A chart using off-diagonal transvections and conjugated
transvections in the missing diagonal directions. -/
def slChartFactor (i : SLChartIndex s) (t : R) : Matrix (Fin (s+1)) (Fin (s+1)) R :=
  match i with
  | Sum.inl p => Matrix.transvection p.val.1 p.val.2 t
  | Sum.inr p => Matrix.transvection p.val 0 1 *
    Matrix.transvection 0 p.val t * Matrix.transvection p.val 0 (-1)

def slChartTangent (i : SLChartIndex s) : Matrix (Fin (s+1)) (Fin (s+1)) R :=
  match i with
  | Sum.inl p => Matrix.single p.val.1 p.val.2 1
  | Sum.inr p => Matrix.single 0 p.val 1 + Matrix.single p.val p.val 1-
      Matrix.single 0 0 1-Matrix.single p.val 0 1

theorem slChartFactor_det (i : SLChartIndex s) (t : R) :
    (slChartFactor i t).det=1 := by
  cases i with
  | inl p => exact Matrix.det_transvection_of_ne _ _ p.property _
  | inr p =>
    simp only [slChartFactor,Matrix.det_mul]
    rw [Matrix.det_transvection_of_ne _ _ p.property,
      Matrix.det_transvection_of_ne _ _ p.property.symm,
      Matrix.det_transvection_of_ne _ _ p.property,one_mul,mul_one]

theorem slChartFactor_zero (i : SLChartIndex s) :
    slChartFactor i (0:R)=1 := by
  cases i with
  | inl p => simp [slChartFactor]
  | inr p => simp [slChartFactor,Matrix.transvection_mul_transvection_same _ _ p.property]

theorem slChartFactor_linear (i : SLChartIndex s) (t : R) :
    slChartFactor i t=1+t • slChartTangent i := by
  cases i with
  | inl p =>
    simp [slChartFactor,slChartTangent,Matrix.transvection,Matrix.smul_single]
  | inr p =>
    simp [slChartFactor,slChartTangent,Matrix.transvection,Matrix.add_mul,Matrix.mul_add,
      p.property.symm,smul_add,smul_sub,Matrix.smul_single]
    ext i j
    simp [Matrix.single_apply]
    split_ifs <;> ring

theorem slChartTangent_trace_zero (i : SLChartIndex s) :
    Matrix.trace (slChartTangent (R:=R) i)=0 := by
  cases i with
  | inl p => exact Matrix.trace_single_eq_of_ne _ _ _ p.property
  | inr p =>
    simp [slChartTangent,Matrix.trace_add,Matrix.trace_sub,
      Matrix.trace_single_eq_of_ne _ _ _ p.property,
      Matrix.trace_single_eq_of_ne _ _ _ p.property.symm]

/-- The chart uses a fixed ordered list, since matrix factors need not
commute. Evaluation of polynomial entries commutes with this product. -/
def slChart (L : List (SLChartIndex s)) (t : SLChartIndex s→R) :
    Matrix (Fin (s+1)) (Fin (s+1)) R :=
  (L.map fun i=>slChartFactor i (t i)).prod

theorem slChart_det (L : List (SLChartIndex s)) (t : SLChartIndex s→R) :
    (slChart L t).det=1 := by
  induction L with
  | nil => simp [slChart]
  | cons i L ih =>
    simp only [slChart,List.map_cons,List.prod_cons,Matrix.det_mul,slChartFactor_det,one_mul]
    exact ih

theorem slChart_zero (L : List (SLChartIndex s)) :
    slChart L (fun _=>(0:R))=1 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change slChartFactor i (0:R)*slChart L (fun _=>0)=1
    rw [slChartFactor_zero,ih,mul_one]

theorem slChart_map {S : Type} [CommRing S] (φ : R→+*S)
    (L : List (SLChartIndex s)) (t : SLChartIndex s→R) :
    (slChart L t).map φ=slChart L (fun i=>φ (t i)) := by
  have h (i : SLChartIndex s) : (slChartFactor i (t i)).map φ=slChartFactor i (φ (t i)) := by
    cases i <;> simp [slChartFactor,Matrix.transvection,Matrix.map_add,Matrix.map_mul,Matrix.map_single]
  induction L with
  | nil => simp [slChart]
  | cons i L ih =>
    change (slChartFactor i (t i)*slChart L t).map φ=slChartFactor i (φ (t i))*slChart L _
    rw [Matrix.map_mul,h,ih]

theorem slChart_at_vector (L : List (SLChartIndex s)) (hL : L.Nodup)
    (i : SLChartIndex s) (hi : i∈L) (t : R) :
    slChart L (fun j=>if j=i then t else 0)=1+t • slChartTangent i := by
  induction L with
  | nil => simp at hi
  | cons a L ih =>
    have hn := List.nodup_cons.mp hL
    change slChartFactor a (if a=i then t else 0)*slChart L (fun j=>if j=i then t else 0)=_
    by_cases ha : a=i
    · subst a
      have hzero : slChart L (fun j=>if j=i then t else 0)=1 := by
        unfold slChart
        rw [List.map_congr_left (fun j hj=>show slChartFactor j (if j=i then t else 0)=slChartFactor j (0:R) from by
          have hj' : j ≠ i := fun he => hn.1 (he ▸ hj)
          simp [hj'])]
        exact slChart_zero L
      rw [ite_eq_left rfl,hzero,mul_one,slChartFactor_linear]
    · rw [ite_eq_right ha,slChartFactor_zero,one_mul]
      exact ih hn.2 ((List.mem_cons.mp hi).resolve_left (Ne.symm ha))

def slPolynomialChart (s : ℕ) : Matrix (Fin (s+1)) (Fin (s+1)) (MvPolynomial (SLChartIndex s) R) :=
  slChart (Finset.univ (α:=SLChartIndex s)).toList MvPolynomial.X

theorem slPolynomialChart_eval (t : SLChartIndex s→R) :
    (slPolynomialChart s (R:=R)).map (MvPolynomial.eval t)=slChart (Finset.univ (α:=SLChartIndex s)).toList t := by
  rw [slPolynomialChart,slChart_map]
  simp

theorem slPolynomialChart_det :
    (slPolynomialChart s (R:=R)).det=1 := slChart_det _ _


/-- The chart directions span the trace-zero matrices. This works over
any commutative ring, including the small residue characteristics. -/
theorem slChartTangent_span (M : Matrix (Fin (s+1)) (Fin (s+1)) R)
    (hM : M.trace=0) :
    M ∈ Submodule.span R (Set.range (slChartTangent (R:=R) (s:=s))) := by
  let S := Submodule.span R (Set.range (slChartTangent (R:=R) (s:=s)))
  have hoff (i j : Fin (s+1)) (h : i≠j) : Matrix.single i j (1:R) ∈ S :=
    Submodule.subset_span ⟨Sum.inl ⟨(i,j),h⟩,rfl⟩
  have hdiag (i : Fin (s+1)) (h : i≠0) :
      Matrix.single i i (1:R)-Matrix.single 0 0 1 ∈ S := by
    have ht : slChartTangent (R:=R) (Sum.inr ⟨i,h⟩) ∈ S :=
      Submodule.subset_span ⟨_,rfl⟩
    have he : Matrix.single i i (1:R)-Matrix.single 0 0 1 =
        slChartTangent (R:=R) (Sum.inr ⟨i,h⟩)-Matrix.single 0 i 1+Matrix.single i 0 1 := by
      simp only [slChartTangent]
      abel
    rw [he]
    exact S.add_mem (S.sub_mem ht (hoff _ _ h.symm)) (hoff _ _ h)
  have hd : Matrix.diagonal M.diag ∈ S := by
    have hz : (∑ i ∈ Finset.univ.erase (0 : Fin (s+1)),M i i) = -M 0 0 := by
      have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin (s+1))) (fun i=>M i i)
        (Finset.mem_univ (0:Fin (s+1)))
      change (∑ i,M i i)=0 at hM
      rw [hM] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    have hdecomp : Matrix.diagonal M.diag =
        ∑ i ∈ Finset.univ.erase (0 : Fin (s+1)), M i i •
          (Matrix.single i i (1:R)-Matrix.single 0 0 1) := by
      have hsum : (∑ i ∈ Finset.univ.erase (0 : Fin (s+1)),Matrix.single i i (M i i)) +
          Matrix.single 0 0 (M 0 0) = Matrix.diagonal M.diag := by
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ _)]
        exact Matrix.sum_single_eq_diagonal _
      have hsmul : ∑ i ∈ Finset.univ.erase (0 : Fin (s+1)),M i i •
          (Matrix.single (0 : Fin (s+1)) (0 : Fin (s+1)) (1:R)) =
          Matrix.single 0 0 (-M 0 0) := by
        rw [←Finset.sum_smul,hz,Matrix.smul_single,smul_eq_mul,mul_one]
      rw [show (∑ i ∈ Finset.univ.erase (0 : Fin (s+1)), M i i •
          (Matrix.single i i (1:R)-Matrix.single 0 0 1)) =
        (∑ i ∈ Finset.univ.erase (0 : Fin (s+1)),Matrix.single i i (M i i)) -
          (∑ i ∈ Finset.univ.erase (0 : Fin (s+1)),M i i • Matrix.single 0 0 1) by
        simp only [smul_sub,Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        simp [Matrix.smul_single]]
      change Matrix.diagonal M.diag =
          (∑ i ∈ Finset.univ.erase (0 : Fin (s+1)),Matrix.single i i (M i i)) -
          (∑ i ∈ Finset.univ.erase (0 : Fin (s+1)),M i i •
            (Matrix.single 0 0 (1:R) : Matrix (Fin (s+1)) (Fin (s+1)) R))
      calc
        _ = (∑ i ∈ Finset.univ.erase (0 : Fin (s+1)),Matrix.single i i (M i i)) +
          Matrix.single 0 0 (M 0 0) := hsum.symm
        _ = (∑ i ∈ Finset.univ.erase (0 : Fin (s+1)),Matrix.single i i (M i i)) -
          Matrix.single 0 0 (-M 0 0) := by rw [← Matrix.single_neg,sub_neg_eq_add]
        _ = _ := congrArg (fun X => (∑ i ∈ Finset.univ.erase (0 : Fin (s+1)),Matrix.single i i (M i i))-X) hsmul.symm
    rw [hdecomp]
    exact S.sum_mem fun i hi=>S.smul_mem _ (hdiag i (Finset.mem_erase.mp hi).1)
  have hoffsum : M-Matrix.diagonal M.diag ∈ S := by
    rw [Matrix.matrix_eq_sum_single (M-Matrix.diagonal M.diag)]
    apply S.sum_mem
    intro i _
    apply S.sum_mem
    intro j _
    by_cases h : i=j
    · subst j
      simp [Matrix.sub_apply]
    · have he : Matrix.single i j ((M-Matrix.diagonal M.diag) i j) =
          M i j • Matrix.single i j (1:R) := by
        simp [Matrix.sub_apply,Matrix.diagonal_apply_ne _ h,Matrix.smul_single]
      rw [he]
      exact S.smul_mem _ (hoff _ _ h)
  have he : M = (M-Matrix.diagonal M.diag)+Matrix.diagonal M.diag := by abel
  rw [he]
  exact S.add_mem hoffsum hd

end SelmerRank
