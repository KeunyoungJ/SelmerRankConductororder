import SelmerRank.TraceFreeTorusWeights

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical BigOperators

namespace SelmerRank

theorem traceFreeExponent_of_differences (scale n : ℕ) (hs : n+1∣scale)
    (p : Fin (n+1)→ℤ) (i : Fin (n+1)) :
    traceFreeExponent scale n (fun j=>p j.succ-p 0) i=
      (scale:ℤ)*p i-(scale/(n+1):ℕ)*(∑ j,p j) := by
  have hsum := traceFreeExponent_sum scale n hs (fun j=>p j.succ-p 0)
  let E := traceFreeExponent scale n (fun j=>p j.succ-p 0)
  have he (k : Fin (n+1)) : E k=E 0+(scale:ℤ)*(p k-p 0) := by
    cases k using Fin.cases with
    | zero => simp
    | succ j =>
      have h := traceFreeExponent_difference scale n (fun j=>p j.succ-p 0) j
      change E j.succ-E 0=(scale:ℤ)*(p j.succ-p 0) at h
      linarith
  have hconst : (n+1:ℤ)*(E 0-(scale:ℤ)*p 0+(scale/(n+1):ℕ)*(∑ j,p j))=0 := by
    change ∑ k,E k=0 at hsum
    rw [Finset.sum_congr rfl (fun k _=>he k)] at hsum
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
      ← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at hsum
    have hdiv : (n+1:ℤ)*(scale/(n+1):ℕ)=scale := by
      exact_mod_cast (show (n+1)*(scale/(n+1))=scale by rw [Nat.mul_comm]; exact Nat.div_mul_cancel hs)
    push_cast at hsum
    calc
      _ = (n+1:ℤ)*E 0+(scale:ℤ)*((∑ j,p j)-(n+1:ℤ)*p 0) := by
        rw [← hdiv] at *
        ring
      _ = 0 := hsum
  have h0 := (mul_eq_zero.mp hconst).resolve_left (by positivity : (n+1:ℤ)≠0)
  change E i=_
  rw [he i]
  linarith

def quadricCartanDifferences (p : Fin 2→ℤ) (q : Fin 4→ℤ) : Fin 1⊕Fin 3→ℤ
  | Sum.inl j=>p j.succ-p 0
  | Sum.inr j=>q j.succ-q 0

def pfaffianCartanDifferences (p q : Fin 5→ℤ) : Fin 4⊕Fin 4→ℤ
  | Sum.inl j=>p j.succ-p 0
  | Sum.inr j=>q j.succ-q 0

theorem quadricCartan_weight (p : Fin 2→ℤ) (q : Fin 4→ℤ)
    (h : (∑ i,p i)+(∑ i,q i)=0) (i : Fin 20) :
    torusWeightValue quadricIntegerWeight (quadricCartanDifferences p q) i=
      4*(p (quadricTorusIndex i).1+q (quadricTorusIndex i).2.1+q (quadricTorusIndex i).2.2) := by
  rw [quadricIntegerWeight_value]
  change traceFreeExponent 4 1 (fun j=>p j.succ-p 0) _+
    traceFreeExponent 4 3 (fun j=>q j.succ-q 0) _+
    traceFreeExponent 4 3 (fun j=>q j.succ-q 0) _=_
  rw [traceFreeExponent_of_differences 4 1 (by decide),
    traceFreeExponent_of_differences 4 3 (by decide),traceFreeExponent_of_differences 4 3 (by decide)]
  norm_num
  linarith

theorem pfaffianCartan_weight (p q : Fin 5→ℤ)
    (h : (∑ i,p i)+2*(∑ i,q i)=0) (i : Fin 50) :
    torusWeightValue pfaffianIntegerWeight (pfaffianCartanDifferences p q) i=
      5*(p (pfaffianTorusIndex i).1+q (pfaffianTorusIndex i).2.1+q (pfaffianTorusIndex i).2.2) := by
  rw [pfaffianIntegerWeight_value]
  change traceFreeExponent 5 4 (fun j=>p j.succ-p 0) _+
    traceFreeExponent 5 4 (fun j=>q j.succ-q 0) _+
    traceFreeExponent 5 4 (fun j=>q j.succ-q 0) _=_
  rw [traceFreeExponent_of_differences 5 4 (by decide),traceFreeExponent_of_differences 5 4 (by decide),
    traceFreeExponent_of_differences 5 4 (by decide)]
  norm_num
  linarith

end SelmerRank
