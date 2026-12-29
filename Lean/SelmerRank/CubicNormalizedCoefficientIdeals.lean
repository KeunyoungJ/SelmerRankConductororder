import SelmerRank.CubicNormalizedTwistedLattice
import SelmerRank.IdealCovolume

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField BigOperators nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def cubicCoefficientExponent (i : Fin 10) (j : Fin 3) : ℤ :=
  1 - (cubicCoefficientExponents i j : ℤ)

def cubicCoefficientIdeal (q : CubicAdelicClass K) (i : Fin 10) : (NFFractionalIdeal K)ˣ :=
  (FractionalIdeal.mk0 K (chosenContent (cubicAdelicChosenClass q).1)) ^ cubicCoefficientExponent i 0 *
  (FractionalIdeal.mk0 K (chosenContent (cubicAdelicChosenClass q).2)) ^ cubicCoefficientExponent i 1

theorem cubicCoefficientIdeal_count (q : CubicAdelicClass K) (v : FinitePrime K) (i : Fin 10) :
    FractionalIdeal.count K v (cubicCoefficientIdeal q i).val =
      cubicCoefficientExponent i 0 * contentAt (chosenContent (cubicAdelicChosenClass q).1) v +
      cubicCoefficientExponent i 1 * contentAt (chosenContent (cubicAdelicChosenClass q).2) v := by
  rw [cubicCoefficientIdeal,Units.val_mul,FractionalIdeal.count_mul _ _ (Units.ne_zero _) (Units.ne_zero _)]
  simp only [Units.val_zpow_eq_zpow_val,FractionalIdeal.count_zpow,FractionalIdeal.coe_mk0]
  rfl

theorem cubicNormalizedWeight_value (q : CubicAdelicClass K) (v : FinitePrime K) (i : Fin 10) :
    localValuation v (cubicDiagonalWeights (quarticClassLocalDiagonal (cubicAdelicChosenClass q).1 v)
      (quarticClassLocalDiagonal (cubicAdelicChosenClass q).2 v) i : LocalField v) =
      WithZero.exp (FractionalIdeal.count K v (cubicCoefficientIdeal q i).val) := by
  rw [cubicCoefficientIdeal_count]
  simp only [cubicDiagonalWeights,Units.val_mul,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,
    map_mul,map_inv₀,map_pow,quarticClassLocalDiagonal_value,←WithZero.exp_nsmul,
    ←WithZero.exp_add,←WithZero.exp_neg,nsmul_eq_mul,cubicCoefficientExponent]
  congr 1
  ring

theorem cubicNormalizedVector_integral_iff (q : CubicAdelicClass K) (x : Fin 10→K) :
    (∀ v i,cubicNormalizedVectorChange q v (fun j=>algebraMap K (LocalField v) (x j)) i∈LocalIntegers v) ↔
      ∀ i,x i∈(cubicCoefficientIdeal q i).val := by
  have he (v : FinitePrime K) (i : Fin 10) :
      cubicNormalizedVectorChange q v (fun j=>algebraMap K (LocalField v) (x j)) i∈LocalIntegers v ↔
        x i=0∨FractionalIdeal.count K v (cubicCoefficientIdeal q i).val≤coeffOrder v (x i) := by
    rw [cubicNormalizedVectorChange,cubicDiagonalVectorChange_apply]
    change localValuation v (_*_)≤1 ↔ _
    rw [map_mul,cubicNormalizedWeight_value]
    by_cases hx : x i=0
    · simp [hx]
    · rw [localValuation_algebraMap_exp v hx,←WithZero.exp_add,←WithZero.exp_zero,WithZero.exp_le_exp,or_iff_right hx]
      omega
  constructor
  · intro h i
    rw [fractionalIdeal_mem_iff_orders _ (cubicCoefficientIdeal q i).ne_zero]
    by_cases hx : x i=0
    · exact Or.inl hx
    · exact Or.inr fun v=>((he v i).mp (h v i)).resolve_left hx
  · intro h v i
    apply (he v i).mpr
    rcases (fractionalIdeal_mem_iff_orders _ (cubicCoefficientIdeal q i).ne_zero (x i)).mp (h i) with hz|hh
    · exact Or.inl hz
    · exact Or.inr (hh v)

def cubicNormalizedCoefficientEquiv (q : CubicAdelicClass K) :
    HomogeneousDiscriminant.GlobalTwistedVectors (cubicNormalizedVectorChange q) ≃
      (∀ i,((cubicCoefficientIdeal q i).val : NFFractionalIdeal K)) where
  toFun x i := ⟨x.val i,(cubicNormalizedVector_integral_iff q x.val).mp x.property i⟩
  invFun x := ⟨fun i=>(x i:K),(cubicNormalizedVector_integral_iff q _).mpr fun i=>(x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cubicCoefficientIdeal_product (q : CubicAdelicClass K) :
    ∏ i,cubicCoefficientIdeal q i=1 := by
  unfold cubicCoefficientIdeal
  have hp (a : (NFFractionalIdeal K)ˣ) (j : Fin 3) (S : Finset (Fin 10)) :
      (∏ i ∈ S, a ^ cubicCoefficientExponent i j) = a ^ (∑ i ∈ S, cubicCoefficientExponent i j) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add]
  rw [Finset.prod_mul_distrib,hp _ 0,hp _ 1]
  have h (j : Fin 3) : ∑ i, cubicCoefficientExponent i j = 0 := by
    fin_cases j <;> norm_num [Fin.sum_univ_succ,cubicCoefficientExponent,cubicCoefficientExponents]
  rw [h,h,zpow_zero,zpow_zero,one_mul]

theorem cubicCoefficientIdeal_norm_product (q : CubicAdelicClass K) :
    ∏ i,FractionalIdeal.absNorm (cubicCoefficientIdeal q i).val=1 := by
  rw [←map_prod,←Units.coe_prod,cubicCoefficientIdeal_product,Units.val_one,map_one]

end SelmerRank
