import SelmerRank.QuarticNormalizedTwistedLattice
import SelmerRank.IdealCovolume

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField BigOperators nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def quarticCoefficientExponent : Fin 5→ℤ := ![-2,-1,0,1,2]

def quarticCoefficientIdeal (q : QuarticAdelicClass K) (i : Fin 5) : (NFFractionalIdeal K)ˣ :=
  (FractionalIdeal.mk0 K (chosenContent (quarticAdelicChosenClass q)))^quarticCoefficientExponent i

theorem quarticCoefficientIdeal_count (q : QuarticAdelicClass K) (v : FinitePrime K) (i : Fin 5) :
    FractionalIdeal.count K v (quarticCoefficientIdeal q i).val=
      quarticCoefficientExponent i*contentAt (chosenContent (quarticAdelicChosenClass q)) v := by
  rw [quarticCoefficientIdeal,Units.val_zpow_eq_zpow_val,FractionalIdeal.count_zpow,FractionalIdeal.coe_mk0]
  rfl

theorem quarticNormalizedWeight_value (q : QuarticAdelicClass K) (v : FinitePrime K) (i : Fin 5) :
    localValuation v (quarticDiagonalWeights (quarticClassLocalDiagonal (quarticAdelicChosenClass q) v) i:LocalField v)=
      WithZero.exp (quarticCoefficientExponent i*contentAt (chosenContent (quarticAdelicChosenClass q)) v) := by
  let t := quarticClassLocalDiagonal (quarticAdelicChosenClass q) v
  let n := contentAt (chosenContent (quarticAdelicChosenClass q)) v
  have ht : localValuation v (t:LocalField v)=WithZero.exp (-n) :=
    quarticClassLocalDiagonal_value _ _
  change localValuation v (quarticDiagonalWeights t i:LocalField v)=WithZero.exp (quarticCoefficientExponent i*n)
  fin_cases i <;> simp [quarticDiagonalWeights,quarticCoefficientExponent,ht,←WithZero.exp_nsmul]

theorem quarticNormalizedVector_integral_iff (q : QuarticAdelicClass K) (x : Fin 5→K) :
    (∀ v i,quarticNormalizedVectorChange q v (fun j=>algebraMap K (LocalField v) (x j)) i∈LocalIntegers v) ↔
      ∀ i,x i∈(quarticCoefficientIdeal q i).val := by
  have he (v : FinitePrime K) (i : Fin 5) :
      quarticNormalizedVectorChange q v (fun j=>algebraMap K (LocalField v) (x j)) i∈LocalIntegers v ↔
        x i=0∨FractionalIdeal.count K v (quarticCoefficientIdeal q i).val≤coeffOrder v (x i) := by
    rw [quarticNormalizedVectorChange,quarticDiagonalVectorChange_apply]
    change localValuation v (_*_)≤1 ↔ _
    rw [map_mul,quarticNormalizedWeight_value,quarticCoefficientIdeal_count]
    by_cases hx : x i=0
    · simp [hx]
    · rw [localValuation_algebraMap_exp v hx,←WithZero.exp_add,←WithZero.exp_zero,WithZero.exp_le_exp,or_iff_right hx]
      omega
  constructor
  · intro h i
    rw [fractionalIdeal_mem_iff_orders _ (quarticCoefficientIdeal q i).ne_zero]
    by_cases hx : x i=0
    · exact Or.inl hx
    · exact Or.inr fun v=>((he v i).mp (h v i)).resolve_left hx
  · intro h v i
    apply (he v i).mpr
    rcases (fractionalIdeal_mem_iff_orders _ (quarticCoefficientIdeal q i).ne_zero (x i)).mp (h i) with hz|hh
    · exact Or.inl hz
    · exact Or.inr (hh v)

def quarticNormalizedCoefficientEquiv (q : QuarticAdelicClass K) :
    HomogeneousDiscriminant.GlobalTwistedVectors (quarticNormalizedVectorChange q) ≃
      (∀ i,((quarticCoefficientIdeal q i).val : NFFractionalIdeal K)) where
  toFun x i := ⟨x.val i,(quarticNormalizedVector_integral_iff q x.val).mp x.property i⟩
  invFun x := ⟨fun i=>(x i:K),(quarticNormalizedVector_integral_iff q _).mpr fun i=>(x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem quarticCoefficientIdeal_product (q : QuarticAdelicClass K) :
    ∏ i,quarticCoefficientIdeal q i=1 := by
  unfold quarticCoefficientIdeal
  simp [Fin.prod_univ_succ,quarticCoefficientExponent]

theorem quarticCoefficientIdeal_norm_product (q : QuarticAdelicClass K) :
    ∏ i,FractionalIdeal.absNorm (quarticCoefficientIdeal q i).val=1 := by
  rw [←map_prod,←Units.coe_prod,quarticCoefficientIdeal_product,Units.val_one,map_one]

end SelmerRank
