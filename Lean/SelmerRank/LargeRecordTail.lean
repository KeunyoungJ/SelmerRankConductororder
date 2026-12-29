import SelmerRank.RawCellData

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Set IsDedekindDomain
open scoped NumberField Classical nonZeroDivisors Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def contentSupport (a : IntegralContent K) : Finset (FinitePrime K) :=
  (eventually_cofinite.mp (contentAt_cofinite a)).toFinset

theorem contentAt_zero_of_not_mem (a : IntegralContent K) (v : FinitePrime K) (hv : v ∉ contentSupport a) :
    contentAt a v = 0 := by
  by_contra h
  exact hv ((eventually_cofinite.mp (contentAt_cofinite a)).mem_toFinset.mpr h)

theorem integral_mem_prime_of_order (v : FinitePrime K) (x : K)
    (hx : x ∈ (1:NFFractionalIdeal K)) (ho : 1 ≤ coeffOrder v x) :
    x ∈ (v.asIdeal:NFFractionalIdeal K) := by
  rw [fractionalIdeal_mem_iff_orders _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)]
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  · right
    intro w
    by_cases hw : w = v
    · subst w
      rwa [FractionalIdeal.count_self]
    · rw [FractionalIdeal.count_maximal_coprime K w (Ne.symm hw)]
      have hh := ((fractionalIdeal_mem_iff_orders (1:NFFractionalIdeal K) one_ne_zero x).mp hx).resolve_left hx0 w
      rwa [FractionalIdeal.count_one] at hh

theorem rawPair_coeff_integral (a : IntegralContent K) (Z : ℝ) (p : Pair K) (hp : p ∈ rawPairs a Z) :
    p.val.1 ∈ (1:NFFractionalIdeal K) ∧ p.val.2 ∈ (1:NFFractionalIdeal K) := by
  have h := (pair_integral_iff_content p a).mpr ((mem_rawPairs a Z p).mp hp).2.2.2.1
  exact ⟨FractionalIdeal.coeIdeal_le_one h.1,FractionalIdeal.coeIdeal_le_one h.2⟩

theorem rawCell_missing_record_additive {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (S : Finset (FinitePrime K)) (hS : twistSpecialPrimes H Γ ⊆ i.1.1) (hI : i.1.1 ⊆ S)
    (a : IntegralContent K) (ha : contentSupport a ⊆ S) (Z W : ℝ) (p : Pair K)
    (hp : p ∈ rawOutsideGoodSet hC (cellCylinder R H hR Γ i S) a Z W i.2.2.1)
    (v : FinitePrime K) (hv : v ∉ S)
    (hbad : localRecord hC (twistSpecialPrimes H Γ) (classFiniteData (pairClass p)) v ≠ none) :
    p ∈ rawPrimeDivisible a Z v := by
  obtain ⟨hc,hq,_,_⟩ := rawCellFinite_spec R H hR Γ i S hS hI a Z W p hp
  have hr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  obtain ⟨hA,hB,_,hpc,_⟩ := (mem_rawPairs a Z p).mp hr
  have hh := excessContent_spec a p hpc
  have hzero : contentAt a v = 0 := contentAt_zero_of_not_mem a v (fun h => hv (ha h))
  have he : normalizedAt a v p = p := by
    apply Subtype.ext
    simp [normalizedAt,hzero,twistPair]
  have hpzero : contentOrder v p = 0 := by
    have ht := excess_content_order a _ p v hh
    rw [he,hc,contentAt] at ht
    simpa [Submonoid.coe_one,FractionalIdeal.count_one] using ht
  let q := integralLocalPair v p hpzero.ge
  have hprim := (integralLocalPair_primitive_iff v p hpzero.ge).mpr hpzero
  have hn := integralLocalPair_nonsingular v p hpzero.ge
  have hl : 2 ≤ localNatOrder v (localDiscriminant v q) := by
    have hspecial : v ∉ twistSpecialPrimes H Γ := fun h => hv (hI (hS h))
    rw [classRecord_eq] at hbad
    have hdisc : 2 ≤ primitiveDisc v (pairClass p) := by
      by_contra h
      exact hbad (ite_eq_right (fun h' => h'.elim hspecial h))
    have hd := congrArg Prod.fst (localDiscConductorData_representative hC v p hpzero)
    change localNatOrder v (localDiscriminant v q) = _ at hd
    rw [hd]
    omega
  have hw : (6:𝓞 K) ∉ v.asIdeal := fun h => hv (hI (hS (wild_subset_twistSpecialPrimes H Γ ((mem_wildPlaces v).mpr h))))
  have hquot : localQuotientOrder hC v q = 0 := by
    rw [integralLocalPair_quotient hC v p _ hpzero,hq,recordQuotient,dite_eq_right (fun h => hv (hI h))]
  have hadd : q ∈ localAdditiveRegion v := by
    rcases localDisc_two_high hC v hw q hprim hn hl with h|h
    · have hz := h.2.2
      omega
    · exact h
  have h₁ : 1 ≤ coeffOrder v p.val.1 := by
    have h := hadd.1
    change localValuation v (algebraMap K (LocalField v) p.val.1) ≤ residueThreshold 1 at h
    rw [localValuation_algebraMap_exp v hA,residueThreshold,WithZero.exp_le_exp] at h
    omega
  have h₂ : 1 ≤ coeffOrder v p.val.2 := by
    have h := hadd.2
    change localValuation v (algebraMap K (LocalField v) p.val.2) ≤ residueThreshold 1 at h
    rw [localValuation_algebraMap_exp v hB,residueThreshold,WithZero.exp_le_exp] at h
    omega
  have hint := rawPair_coeff_integral a Z p hr
  exact Finset.mem_filter.mpr ⟨hr,integral_mem_prime_of_order v _ hint.1 h₁,integral_mem_prime_of_order v _ hint.2 h₂⟩

def primeSquareTail (S : Finset (FinitePrime K)) : ℝ :=
  (∑' v : FinitePrime K, 1/primeNorm v^2) - ∑ v ∈ S, 1/primeNorm v^2

theorem primeSquareTail_limit : Tendsto (primeSquareTail (K:=K)) atTop (𝓝 0) := by
  have hs : Summable (fun v : FinitePrime K => 1/primeNorm v^2) := by
    simpa only [Real.rpow_ofNat] using (primeNorm_series (K:=K) (s:=2) (by norm_num))
  have h := (tendsto_const_nhds (x := ∑' v : FinitePrime K, 1/primeNorm v^2)).sub hs.hasSum
  change Tendsto (primeSquareTail (K:=K)) atTop (𝓝 _) at h
  simpa only [sub_self] using h

theorem primeSquareTail_bound (S T : Finset (FinitePrime K)) (h : Disjoint S T) :
    (∑ v ∈ T, 1/primeNorm v^2) ≤ primeSquareTail S := by
  have hs : Summable (fun v : FinitePrime K => 1/primeNorm v^2) := by
    simpa only [Real.rpow_ofNat] using (primeNorm_series (K:=K) (s:=2) (by norm_num))
  have hh := hs.sum_le_tsum (S∪T) (fun _ _ => by positivity)
  rw [Finset.sum_union h] at hh
  unfold primeSquareTail
  linarith

end SelmerRank
