import SelmerRank.TorusWeightInvariant
import SelmerRank.QuadricHomogeneousData
import SelmerRank.PfaffianDiscriminant

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix
open scoped Classical BigOperators

namespace SelmerRank

/-- Integral traceless weights using differences from the first
diagonal entry. The scale is divisible by the dimension. -/
def traceFreeWeight (scale n : ℕ) (i : Fin (n+1)) (j : Fin n) : ℤ :=
  (if i=j.succ then (scale:ℤ) else 0)-(scale/(n+1):ℕ)

def traceFreeExponent (scale n : ℕ) (l : Fin n→ℤ) (i : Fin (n+1)) : ℤ :=
  ∑ j,traceFreeWeight scale n i j*l j

theorem traceFreeWeight_sum (scale n : ℕ) (h : n+1∣scale) (j : Fin n) :
    ∑ i : Fin (n+1),traceFreeWeight scale n i j=0 := by
  unfold traceFreeWeight
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [Finset.mem_univ,ite_true]
  have hdiv : (n+1)*(scale/(n+1))=scale := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel h
  have hdiv' : ((n+1:ℕ):ℤ)*(scale/(n+1):ℕ)=scale := by exact_mod_cast hdiv
  omega

theorem traceFreeExponent_sum (scale n : ℕ) (h : n+1∣scale) (l : Fin n→ℤ) :
    ∑ i : Fin (n+1),traceFreeExponent scale n l i=0 := by
  unfold traceFreeExponent
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul,traceFreeWeight_sum scale n h j,zero_mul]

theorem traceFreeExponent_difference (scale n : ℕ) (l : Fin n→ℤ) (j : Fin n) :
    traceFreeExponent scale n l j.succ-traceFreeExponent scale n l 0=(scale:ℤ)*l j := by
  unfold traceFreeExponent
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  have h (k : Fin n) : traceFreeWeight scale n j.succ k-traceFreeWeight scale n 0 k=
      if k=j then (scale:ℤ) else 0 := by
    unfold traceFreeWeight
    simp [eq_comm]
  simp_rw [h]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem traceFreeExponent_injective (scale n : ℕ) (hs : 0<scale) :
    Function.Injective (traceFreeExponent scale n) := by
  intro l l' h
  funext j
  have he : (scale:ℤ)*l j=(scale:ℤ)*l' j := by
    rw [← traceFreeExponent_difference, h,traceFreeExponent_difference]
  exact mul_left_cancel₀ (by exact_mod_cast hs.ne') he

def quadricIndexPair : Fin 10→Fin 4×Fin 4 :=
  ![(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]

def quadricTorusIndex (i : Fin 20) : Fin 2×Fin 4×Fin 4 :=
  (⟨i.val/10,by omega⟩,quadricIndexPair ⟨i.val%10,by omega⟩)

def quadricIntegerWeight (i : Fin 20) (j : Fin 1⊕Fin 3) : ℤ :=
  let p := quadricTorusIndex i
  match j with
  | Sum.inl z=>traceFreeWeight 4 1 p.1 z
  | Sum.inr z=>traceFreeWeight 4 3 p.2.1 z+traceFreeWeight 4 3 p.2.2 z

def quadricTorusFirst (l : Fin 1⊕Fin 3→ℤ) : Fin 2→ℤ :=
  traceFreeExponent 4 1 (l∘Sum.inl)
def quadricTorusSecond (l : Fin 1⊕Fin 3→ℤ) : Fin 4→ℤ :=
  traceFreeExponent 4 3 (l∘Sum.inr)

theorem quadricIntegerWeight_value (l : Fin 1⊕Fin 3→ℤ) (i : Fin 20) :
    torusWeightValue quadricIntegerWeight l i=
      quadricTorusFirst l (quadricTorusIndex i).1+
        quadricTorusSecond l (quadricTorusIndex i).2.1+quadricTorusSecond l (quadricTorusIndex i).2.2 := by
  unfold torusWeightValue
  rw [Fintype.sum_sum_type]
  simp only [quadricIntegerWeight,quadricTorusFirst,quadricTorusSecond,traceFreeExponent,Function.comp_apply,
    add_mul,Finset.sum_add_distrib]
  ring

def pfaffianTorusIndex (i : Fin 50) : Fin 5×Fin 5×Fin 5 :=
  (⟨i.val/10,by omega⟩,pfaffianIndexPair ⟨i.val%10,by omega⟩)

def pfaffianIntegerWeight (i : Fin 50) (j : Fin 4⊕Fin 4) : ℤ :=
  let p := pfaffianTorusIndex i
  match j with
  | Sum.inl z=>traceFreeWeight 5 4 p.1 z
  | Sum.inr z=>traceFreeWeight 5 4 p.2.1 z+traceFreeWeight 5 4 p.2.2 z

def pfaffianTorusFirst (l : Fin 4⊕Fin 4→ℤ) : Fin 5→ℤ :=
  traceFreeExponent 5 4 (l∘Sum.inl)
def pfaffianTorusSecond (l : Fin 4⊕Fin 4→ℤ) : Fin 5→ℤ :=
  traceFreeExponent 5 4 (l∘Sum.inr)

theorem pfaffianIntegerWeight_value (l : Fin 4⊕Fin 4→ℤ) (i : Fin 50) :
    torusWeightValue pfaffianIntegerWeight l i=
      pfaffianTorusFirst l (pfaffianTorusIndex i).1+
        pfaffianTorusSecond l (pfaffianTorusIndex i).2.1+pfaffianTorusSecond l (pfaffianTorusIndex i).2.2 := by
  unfold torusWeightValue
  rw [Fintype.sum_sum_type]
  simp only [pfaffianIntegerWeight,pfaffianTorusFirst,pfaffianTorusSecond,traceFreeExponent,Function.comp_apply,
    add_mul,Finset.sum_add_distrib]
  ring

end SelmerRank
