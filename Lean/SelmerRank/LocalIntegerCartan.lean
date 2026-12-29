import SelmerRank.RepresentationCartanDenominator
import SelmerRank.LocalProjectiveMatrixCoset

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localUniformizerIntPow_add (a b : ℤ) :
    localUniformizerIntPow v (a+b)=localUniformizerIntPow v a*localUniformizerIntPow v b := by
  simp only [localUniformizerIntPow,_root_.zpow_add,Units.val_mul,map_mul]

theorem localUniformizerIntPow_ne_zero (a : ℤ) : localUniformizerIntPow v a≠0 := by
  intro h
  have hv := localUniformizerIntPow_value v a
  rw [h,map_zero] at hv
  exact WithZero.exp_ne_zero hv.symm

def localIntegerCartanDiagonal {n : ℕ} (p : Fin n→ℤ) : Matrix (Fin n) (Fin n) (LocalField v) :=
  Matrix.diagonal (fun i=>localUniformizerIntPow v (p i))

theorem localValuation_prod_exp {ι : Type} (s : Finset ι) (f : ι→ℤ) :
    (∏ i∈s,WithZero.exp (f i))=WithZero.exp (∑ i∈s,f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,WithZero.exp_add]

theorem localIntegerCartanDiagonal_det {n : ℕ} (p : Fin n→ℤ) :
    localValuation v (localIntegerCartanDiagonal v p).det=WithZero.exp (-(∑ i,p i)) := by
  rw [localIntegerCartanDiagonal,Matrix.det_diagonal,map_prod]
  simp only [localUniformizerIntPow_value]
  rw [localValuation_prod_exp,Finset.sum_neg_distrib]

theorem localMatrix_integer_cartan {n : ℕ} (g : Matrix (Fin (n+1)) (Fin (n+1)) (LocalField v))
    (hg : g.det≠0) :
    ∃ p : Fin (n+1)→ℤ,Monotone p ∧
      ∃ U V : Matrix (Fin (n+1)) (Fin (n+1)) (LocalField v),localGL v U ∧ localGL v V ∧
        g=U*localIntegerCartanDiagonal v p*V := by
  obtain ⟨z,hz,k,hk,hk0,U,V,hU,hV,he⟩ := localMatrix_cartan v g hg
  let a := -(localValuation v z).log
  let c := z/localUniformizerIntPow v a
  have hc : localValuation v c=1 := by
    change localValuation v (z/localUniformizerIntPow v a)=1
    rw [map_div₀,localUniformizerIntPow_value]
    have h : -(a:ℤ)=(localValuation v z).log := by simp [a]
    rw [h,WithZero.exp_log ((localValuation v).ne_zero_iff.mpr hz),div_self ((localValuation v).ne_zero_iff.mpr hz)]
  let p := fun i=>(a:ℤ)+k i
  have hdiag : localIntegerCartanDiagonal v p=localUniformizerIntPow v a • localCartanDiagonal v k := by
    apply Matrix.ext
    intro i j
    by_cases hij : i=j
    · subst j
      rw [localIntegerCartanDiagonal,Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul,
        localCartanDiagonal,Matrix.diagonal_apply_eq,localUniformizerIntPow_add]
      rfl
    · simp [localIntegerCartanDiagonal,localCartanDiagonal,hij]
  have hcu : localGL v (c • U) := by
    refine ⟨?_,?_⟩
    · intro i j
      simpa only [Matrix.smul_apply,smul_eq_mul,map_mul,hc,one_mul] using hU.1 i j
    · rw [Matrix.det_smul,map_mul,map_pow,hc,one_pow,one_mul,hU.2]
  refine ⟨p,fun i j hij=>by dsimp [p]; exact add_le_add_right (Int.ofNat_le.mpr (hk hij)) _,c • U,V,hcu,hV,?_⟩
  rw [he,hdiag,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.smul_mul]
  congr 1
  dsimp [c]
  exact (div_mul_cancel₀ z (localUniformizerIntPow_ne_zero v a)).symm

theorem localMatrix_integer_cartan_det {n : ℕ} (p : Fin n→ℤ)
    (U V : Matrix (Fin n) (Fin n) (LocalField v)) (hU : localGL v U) (hV : localGL v V) :
    localValuation v (U*localIntegerCartanDiagonal v p*V).det=WithZero.exp (-(∑ i,p i)) := by
  simp only [Matrix.det_mul,map_mul,hU.2,hV.2,one_mul,mul_one,localIntegerCartanDiagonal_det]

theorem localIntegerCartan_det_constraint {m n k : ℕ} (p : Fin m→ℤ) (q : Fin n→ℤ)
    (U V : Matrix (Fin m) (Fin m) (LocalField v)) (W X : Matrix (Fin n) (Fin n) (LocalField v))
    (hU : localGL v U) (hV : localGL v V) (hW : localGL v W) (hX : localGL v X)
    (hdet : (U*localIntegerCartanDiagonal v p*V).det*(W*localIntegerCartanDiagonal v q*X).det^k=1) :
    (∑ i,p i)+(k:ℤ)*(∑ i,q i)=0 := by
  have h := congrArg (localValuation v) hdet
  simp only [map_mul,map_pow,map_one,localMatrix_integer_cartan_det v p U V hU hV,
    localMatrix_integer_cartan_det v q W X hW hX] at h
  rw [← WithZero.exp_nsmul,nsmul_eq_mul,← WithZero.exp_add,← WithZero.exp_zero,WithZero.exp_injective.eq_iff] at h
  linarith

theorem localIntegerCartan_bounded_coset {n d : ℕ} (p : Fin (n+1)→ℤ) (hp : Monotone p)
    (U V : Matrix (Fin (n+1)) (Fin (n+1)) (LocalField v)) (hU : localGL v U) (hV : localGL v V)
    (hd : ∀ i,p i-p 0≤d) :
    Quotient.mk (localProjectiveMatrixSetoid v (n+1)) (U*localIntegerCartanDiagonal v p*V)∈
      boundedLocalProjectiveMatrixCosets v (n+1) d := by
  have hnon (i : Fin (n+1)) : 0≤p i-p 0 := sub_nonneg.mpr (hp (Fin.zero_le i))
  let k (i : Fin (n+1)) : Fin (d+1) := ⟨(p i-p 0).toNat,by
    have h := Int.toNat_of_nonneg (hnon i)
    have hh := hd i
    omega⟩
  have he (i : Fin (n+1)) : p i=p 0+(k i).val := by
    change p i=p 0+((p i-p 0).toNat:ℤ)
    rw [Int.toNat_of_nonneg (hnon i)]
    ring
  have hdiag : localIntegerCartanDiagonal v p=localUniformizerIntPow v (p 0) •
      localCartanDiagonal v (fun i=>(k i).val) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i=j
    · subst j
      rw [localIntegerCartanDiagonal,Matrix.diagonal_apply_eq,he i,localUniformizerIntPow_add,
        Matrix.smul_apply,smul_eq_mul,localCartanDiagonal,Matrix.diagonal_apply_eq]
      rfl
    · simp [localIntegerCartanDiagonal,localCartanDiagonal,hij]
  refine ⟨k,U,hU,Quotient.sound ⟨localUniformizerIntPow v (p 0),
    localUniformizerIntPow_ne_zero v (p 0),V,hV,?_⟩⟩
  rw [hdiag,Matrix.mul_smul,Matrix.smul_mul]

end SelmerRank
