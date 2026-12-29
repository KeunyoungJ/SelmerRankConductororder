import SelmerRank.QuarticAdelicUpperProduct
import SelmerRank.PairContent

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField IsDedekindDomain Filter
open scoped Classical MatrixGroups NumberField BigOperators nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def quarticAdelicOrder (t : ∀ v : FinitePrime K,(LocalField v)ˣ) (v : FinitePrime K) : ℤ :=
  -(localValuation v (t v:LocalField v)).log

theorem quarticAdelicOrder_cofinite (t : ∀ v : FinitePrime K,(LocalField v)ˣ)
    (ht : ∀ᶠ v in cofinite,t v=1) : ∀ᶠ v in cofinite,quarticAdelicOrder t v=0 :=
  ht.mono fun v hv=>by simp [quarticAdelicOrder,hv]

def quarticAdelicIdeal (t : ∀ v : FinitePrime K,(LocalField v)ˣ) : NFFractionalIdeal K :=
  ∏ᶠ v : FinitePrime K,(v.asIdeal : NFFractionalIdeal K)^quarticAdelicOrder t v

theorem quarticAdelicIdeal_ne_zero (t : ∀ v : FinitePrime K,(LocalField v)ˣ) :
    quarticAdelicIdeal t≠0 :=
  finprod_ne_zero fun v=>zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)

theorem quarticAdelicIdeal_count (t : ∀ v : FinitePrime K,(LocalField v)ˣ)
    (ht : ∀ᶠ v in cofinite,t v=1) (v : FinitePrime K) :
    FractionalIdeal.count K v (quarticAdelicIdeal t)=quarticAdelicOrder t v :=
  FractionalIdeal.count_finprod K v _ (quarticAdelicOrder_cofinite t ht)

def quarticAdelicIdealClass (t : ∀ v : FinitePrime K,(LocalField v)ˣ) : ClassGroup (𝓞 K) :=
  ClassGroup.mk K (Units.mk0 (quarticAdelicIdeal t) (quarticAdelicIdeal_ne_zero t))

/-- A nonzero fractional ideal is principal times the chosen integral
ideal representing its class. -/
theorem fractionalIdeal_chosenContent (I : NFFractionalIdeal K) (hI : I≠0) :
    ∃ z : Kˣ,I=FractionalIdeal.spanSingleton (𝓞 K)⁰ (z:K)*
      ((chosenContent (ClassGroup.mk K (Units.mk0 I hI))).val : NFFractionalIdeal K) := by
  let U := Units.mk0 I hI
  let A := chosenContent (ClassGroup.mk K U)
  let J := FractionalIdeal.mk0 K A
  have hj : ClassGroup.mk K J=ClassGroup.mk K U := by
    rw [ClassGroup.mk_mk0,chosenContent_class]
  have hc : ClassGroup.mk K (U*J⁻¹)=1 := by rw [map_mul,map_inv,hj,mul_inv_cancel]
  obtain ⟨z,hz⟩ := (FractionalIdeal.isPrincipal_iff ((U*J⁻¹ : (NFFractionalIdeal K)ˣ):NFFractionalIdeal K)).mp
    ((ClassGroup.mk_eq_one_iff).mp hc)
  have hzn : z≠0 := by
    intro h
    rw [h,map_zero] at hz
    exact (U*J⁻¹).ne_zero hz
  refine ⟨Units.mk0 z hzn,?_⟩
  change U.val=FractionalIdeal.spanSingleton (𝓞 K)⁰ z * J.val
  rw [←hz,Units.val_mul,Units.val_inv_eq_inv_val,mul_assoc,inv_mul_cancel₀ J.ne_zero,mul_one]

def quarticClassLocalDiagonal (c : ClassGroup (𝓞 K)) (v : FinitePrime K) : (LocalField v)ˣ :=
  Units.mk0 (localUniformizerPow v (contentAt (chosenContent c) v).toNat)
    (localUniformizerPow_nonzero v _)

theorem quarticClassLocalDiagonal_cofinite (c : ClassGroup (𝓞 K)) :
    ∀ᶠ v in cofinite,quarticClassLocalDiagonal c v=1∧(0:LocalField v)=0 := by
  filter_upwards [contentAt_cofinite (chosenContent c)] with v hv
  refine ⟨?_,rfl⟩
  apply Units.ext
  change localUniformizerPow v (contentAt (chosenContent c) v).toNat=1
  rw [hv,Int.toNat_zero,localUniformizerPow_zero]

def quarticClassDiagonal (c : ClassGroup (𝓞 K)) : QuarticFiniteAdeles K :=
  quarticAdelicUpper (quarticClassLocalDiagonal c) (fun _=>0) (quarticClassLocalDiagonal_cofinite c)

theorem quarticClassLocalDiagonal_value (c : ClassGroup (𝓞 K)) (v : FinitePrime K) :
    localValuation v (quarticClassLocalDiagonal c v:LocalField v)=WithZero.exp (-contentAt (chosenContent c) v) := by
  change localValuation v (localUniformizerPow v (contentAt (chosenContent c) v).toNat)=_
  rw [localUniformizerPow_value,residueThreshold,Int.toNat_of_nonneg (contentAt_nonneg _ _)]

theorem quarticAdelicIdeal_factor (t : ∀ v : FinitePrime K,(LocalField v)ˣ)
    (ht : ∀ᶠ v in cofinite,t v=1) :
    ∃ z : Kˣ,∀ v : FinitePrime K,localValuation v (t v:LocalField v)=
      localValuation v (algebraMap K (LocalField v) (z:K))*
        localValuation v (quarticClassLocalDiagonal (quarticAdelicIdealClass t) v:LocalField v) := by
  obtain ⟨z,hz⟩ := fractionalIdeal_chosenContent (quarticAdelicIdeal t) (quarticAdelicIdeal_ne_zero t)
  refine ⟨z,fun v=>?_⟩
  let c := quarticAdelicIdealClass t
  have hcount := congrArg (FractionalIdeal.count K v) hz
  have hz0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ (z:K)≠0 := by simp [z.ne_zero]
  have ha0 : ((chosenContent c).val : NFFractionalIdeal K)≠0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero (chosenContent c).property)
  change FractionalIdeal.count K v (quarticAdelicIdeal t)=
    FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (z:K)*((chosenContent c).val:NFFractionalIdeal K)) at hcount
  rw [quarticAdelicIdeal_count t ht,FractionalIdeal.count_mul _ _ hz0 ha0,←ordPrime_eq_count] at hcount
  change -(localValuation v (t v:LocalField v)).log=ordPrime K v z+contentAt (chosenContent c) v at hcount
  change localValuation v (t v:LocalField v)=localValuation v (algebraMap K (LocalField v) (z:K))*
    localValuation v (quarticClassLocalDiagonal c v:LocalField v)
  rw [localValuation_algebraMap_exp v z.ne_zero,coeffOrder_unit,quarticClassLocalDiagonal_value,←WithZero.exp_add]
  have ht0 : localValuation v (t v:LocalField v)≠0 := (localValuation v).ne_zero_iff.mpr (t v).ne_zero
  nth_rw 1 [←WithZero.exp_log ht0]
  congr 1
  omega

end SelmerRank
