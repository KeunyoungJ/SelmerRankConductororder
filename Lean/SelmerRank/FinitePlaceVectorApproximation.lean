import SelmerRank.FractionalCRT
import SelmerRank.LocalIntegerCartan

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem localValuation_le_exp_toNat_log (v : FinitePrime K) (x : LocalField v) :
    localValuation v x≤WithZero.exp ((localValuation v x).log.toNat:ℤ) := by
  by_cases hx : x=0
  · simp [hx]
  · have h := (localValuation v).ne_zero_iff.mpr hx
    nth_rw 1 [←WithZero.exp_log h]
    apply WithZero.exp_le_exp.mpr
    omega

/-- Simultaneous approximation at any finite set of finite places,
with integrality at every other finite place. This follows from the
actual fractional ideal CRT, and allows arbitrary local field targets. -/
theorem finitePlaceVector_approximation (S : Finset (FinitePrime K)) (d : ℕ)
    (n : S→ℕ) (z : ∀ v : S,Fin d→LocalField v.val) :
    ∃ x : Fin d→K,
      (∀ v∉S,∀ i,localValuation v (algebraMap K (LocalField v) (x i))≤1) ∧
      (∀ v : S,∀ i,localValuation v.val (algebraMap K (LocalField v.val) (x i)-z v i)≤
        residueThreshold (n v)) := by
  let m (v : S) : ℕ := ∑ i : Fin d,(localValuation v.val (z v i)).log.toNat
  let f (v : FinitePrime K) : ℕ := if hv : v∈S then m ⟨v,hv⟩ else 0
  have hf : ∀ᶠ v in Filter.cofinite,f v=0 := by
    apply Filter.eventually_cofinite.mpr
    apply S.finite_toSet.subset
    intro v hv
    by_contra hn
    apply hv
    exact dite_eq_right (show v∉S from hn)
  let J : NFFractionalIdeal K := idealOfOrders f
  have hJ : J≠0 := FractionalIdeal.coeIdeal_ne_zero.mpr (idealOfOrders_nonzero f hf)
  let I := J⁻¹
  have hI : I≠0 := inv_ne_zero hJ
  have hcount (v : FinitePrime K) : FractionalIdeal.count K v I=-(f v:ℤ) := by
    change FractionalIdeal.count K v J⁻¹=_
    rw [FractionalIdeal.count_inv]
    change -FractionalIdeal.count K v (↑(idealOfOrders f) : NFFractionalIdeal K)=_
    rw [idealOfOrders_count f hf]
  let u (v : S) := localUniformizerIntPow v.val (m v)
  have hu (v : S) : localValuation v.val (u v)=residueThreshold (m v) :=
    localUniformizerIntPow_value _ _
  have hzb (v : S) (i : Fin d) : localValuation v.val (z v i)≤WithZero.exp (m v:ℤ) := by
    refine (localValuation_le_exp_toNat_log v.val (z v i)).trans (WithZero.exp_le_exp.mpr ?_)
    exact_mod_cast (Finset.single_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin d)))=>Nat.zero_le
      ((localValuation v.val (z v j)).log.toNat)) (Finset.mem_univ i) :
      (localValuation v.val (z v i)).log.toNat≤m v)
  let y (v : S) (i : Fin d) : LocalIntegers v.val :=
    ⟨u v*z v i,by
      change localValuation v.val (u v*z v i)≤1
      rw [map_mul,hu,residueThreshold]
      exact (mul_le_mul' le_rfl (hzb v i)).trans (by rw [←WithZero.exp_add,neg_add_cancel,WithZero.exp_zero])⟩
  choose a ha using fun i=>fractionalResidueTuple_surjective I hI S (fun v=>m v+n v)
    (fun v=>Ideal.Quotient.mk _ (y v i))
  refine ⟨fun i=>(a i).val,?_ ,?_⟩
  · intro v hv i
    have hh := (fractionalIdeal_mem_iff_orders I hI (a i).val).mp (a i).property
    rcases hh with hz | hh
    · simp [hz]
    · apply localValuation_algebraMap_le_one
      have hc := hh v
      rw [hcount,show f v=0 by simp [f,hv],Nat.cast_zero,neg_zero] at hc
      exact hc
  · intro v i
    have hres := congrFun (ha i) v
    change Ideal.Quotient.mk _ (fractionalLocalMap I hI v.val (a i))=
      Ideal.Quotient.mk _ (y v i) at hres
    have hmem : fractionalLocalMap I hI v.val (a i)-y v i∈localResidueIdeal v.val (m v+n v) := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub,hres,sub_self]
    rw [mem_localResidueIdeal] at hmem
    have hnormalized : (fractionalLocalMap I hI v.val (a i):LocalField v.val)=
        u v*algebraMap K (LocalField v.val) (a i).val := by
      change algebraMap K (LocalField v.val) ((globalUniformizer v.val)^
        (-FractionalIdeal.count K v.val I) : Kˣ)*_=_
      rw [hcount,show f v.val=m v by simp [f,v.property],neg_neg]
      rfl
    change localValuation v.val ((fractionalLocalMap I hI v.val (a i):LocalField v.val)-
      (y v i:LocalField v.val))≤_ at hmem
    rw [hnormalized,show (y v i:LocalField v.val)=u v*z v i from rfl,←mul_sub,map_mul,hu] at hmem
    apply (mul_le_mul_iff_left₀ (show 0<residueThreshold (m v) from WithZero.exp_pos)).mp
    have hp : residueThreshold (n v)*residueThreshold (m v)=residueThreshold (m v+n v) := by
      rw [mul_comm]
      unfold residueThreshold
      rw [←WithZero.exp_add,Nat.cast_add,neg_add]
    rw [hp,mul_comm]
    exact hmem

end SelmerRank
