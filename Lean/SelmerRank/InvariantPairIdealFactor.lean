import SelmerRank.InvariantPairSquareDivisor
import SelmerRank.HomogeneousDiscriminantScale

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField Filter
open scoped Classical NumberField nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem idealOfOrders_dvd_of_le (f g : FinitePrime K→ℕ)
    (hf : ∀ᶠ v in cofinite,f v=0) (hg : ∀ᶠ v in cofinite,g v=0)
    (hle : ∀ v,f v≤g v) : idealOfOrders f∣idealOfOrders g := by
  let h := fun v=>g v-f v
  have hh : ∀ᶠ v in cofinite,h v=0 := by filter_upwards [hg] with v hv; simp [h,hv]
  have he : (fun v=>f v+h v)=g := by funext v; exact Nat.add_sub_of_le (hle v)
  exact ⟨idealOfOrders h,by rw [← idealOfOrders_add f h hf hh,he]⟩

omit [NumberField K] in
theorem idealOfOrders_mulNat (f : FinitePrime K→ℕ) (hf : ∀ᶠ v in cofinite,f v=0) (k : ℕ) :
    idealOfOrders (fun v=>k*f v)=(idealOfOrders f)^k := by
  induction k with
  | zero => simp only [idealOfOrders,Nat.zero_mul,pow_zero,finprod_one]
  | succ k ih =>
    simp_rw [Nat.succ_mul]
    rw [idealOfOrders_add _ _ (hf.mono fun v h=>by simp [h]) hf,ih,pow_succ]

namespace HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)

theorem scale_leading (c : ℤ) (hc : c≠0) : (D.scale c hc).leading=c*D.leading := by
  simp [leading,scale]

theorem scale_exceptional_of_mem (c : ℤ) (hc : c≠0) (v : FinitePrime K) (hv : (c:𝓞 K)∈v.asIdeal) :
    v∈(D.scale c hc).exceptionalPlaces K := by
  unfold exceptionalPlaces
  apply Finset.mem_union_left
  rw [Set.Finite.mem_toFinset,D.scale_leading,Int.cast_mul]
  rw [mul_comm]
  exact v.asIdeal.mul_mem_left _ hv

theorem scale_exceptional_wild (c : ℤ) (hc : c≠0) (h6 : (6:ℤ)∣c) (v : FinitePrime K)
    (hv : (6:𝓞 K)∈v.asIdeal) : v∈(D.scale c hc).exceptionalPlaces K := by
  obtain ⟨t,ht⟩ := h6
  apply D.scale_exceptional_of_mem c hc v
  rw [ht,Int.cast_mul,Int.cast_ofNat,mul_comm]
  exact v.asIdeal.mul_mem_left _ hv

end HomogeneousDiscriminant

namespace IntegralInvariantDiscriminant
variable {n e : ℕ} {D : HomogeneousDiscriminant n e} (I : IntegralInvariantDiscriminant D)

def integralContentOfVector (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) : Ideal (𝓞 K) :=
  idealOfOrders fun v=>(contentOrder v (I.pairOfVector x hx)).toNat

theorem integralContentOfVector_coe (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) :
    (I.integralContentOfVector x hx:NFFractionalIdeal K)=contentIdeal (I.pairOfVector x hx) := by
  let f := fun v=>(contentOrder v (I.pairOfVector x hx)).toNat
  have hf : ∀ᶠ v in cofinite,f v=0 := (contentOrder_cofinite (I.pairOfVector x hx)).mono fun v h=>by simp [f,h]
  have hne : (I.integralContentOfVector x hx:NFFractionalIdeal K)≠0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (idealOfOrders_nonzero f hf)
  have he (v : FinitePrime K) : FractionalIdeal.count K v (I.integralContentOfVector x hx:NFFractionalIdeal K)=
      FractionalIdeal.count K v (contentIdeal (I.pairOfVector x hx)) := by
    rw [contentIdeal_count]
    change FractionalIdeal.count K v (idealOfOrders f:NFFractionalIdeal K)=_
    rw [idealOfOrders_count f hf,Int.toNat_of_nonneg (I.pairOfVector_content_nonneg x hx v)]
  exact le_antisymm ((fractionalIdeal_le_iff_counts hne (contentIdeal_ne_zero _)).mpr fun v=>(he v).ge)
    ((fractionalIdeal_le_iff_counts (contentIdeal_ne_zero _) hne).mpr fun v=>(he v).le)

theorem integralContentOfVector_pow_dvd_badIdeal (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) :
    (I.integralContentOfVector x hx)^12∣(D.badIdeal x).val := by
  let f := fun v=>(contentOrder v (I.pairOfVector x hx)).toNat
  have hf : ∀ᶠ v in cofinite,f v=0 := (contentOrder_cofinite (I.pairOfVector x hx)).mono fun v h=>by simp [f,h]
  change (idealOfOrders f)^12∣idealOfOrders (D.badOrder x)
  rw [← idealOfOrders_mulNat f hf 12]
  apply idealOfOrders_dvd_of_le _ _ (hf.mono fun v h=>by simp [h]) (D.badOrder_cofinite x)
  intro v
  have h := I.contentOrder_le_badOrder x hx v
  have hc : (f v:ℤ)=contentOrder v (I.pairOfVector x hx) :=
    Int.toNat_of_nonneg (I.pairOfVector_content_nonneg x hx v)
  exact_mod_cast (show (12:ℤ)*(f v:ℤ)≤D.badOrder x v by rw [hc]; exact h)

end IntegralInvariantDiscriminant

namespace HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)

def squareDiscOrder (x : Fin (n+1)→𝓞 K) (v : FinitePrime K) : ℕ :=
  let ν := (coeffOrder v (algebraMap (𝓞 K) K (D.eval x))).toNat
  if v∈D.exceptionalPlaces K ∨ 2≤ν then ν else 0

theorem squareDiscOrder_cofinite (x : Fin (n+1)→𝓞 K) :
    ∀ᶠ v in cofinite,D.squareDiscOrder x v=0 := by
  filter_upwards [coeffOrder_cofinite (algebraMap (𝓞 K) K (D.eval x))] with v hv
  simp [squareDiscOrder,hv]

def squareDiscIdeal (x : Fin (n+1)→𝓞 K) : Ideal (𝓞 K) :=
  idealOfOrders (D.squareDiscOrder x)

end HomogeneousDiscriminant

namespace IntegralInvariantDiscriminant
variable {n e : ℕ} {D : HomogeneousDiscriminant n e} (I : IntegralInvariantDiscriminant D)

theorem squareDiscIdeal_dvd_bad_mul_quotient_sq (hC : LocalConductorInput K)
    (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0)
    (h6 : ∀ v : FinitePrime K,v∉D.exceptionalPlaces K→(6:𝓞 K)∉v.asIdeal) :
    D.squareDiscIdeal x∣(D.badIdeal x).val*conductorQuotientIdeal hC (pairClass (I.pairOfVector x hx))^2 := by
  let q := quotientExponent hC (pairClass (I.pairOfVector x hx))
  have hq := quotientExponent_cofinite hC (pairClass (I.pairOfVector x hx))
  change idealOfOrders (D.squareDiscOrder x)∣idealOfOrders (D.badOrder x)*(idealOfOrders q)^2
  rw [← idealOfOrders_mulNat q hq 2,← idealOfOrders_add (D.badOrder x) _ (D.badOrder_cofinite x)
    (hq.mono fun v h=>by simp [q,h])]
  apply idealOfOrders_dvd_of_le _ _ (D.squareDiscOrder_cofinite x)
    (by filter_upwards [D.badOrder_cofinite x,hq] with v hb hq'; simp [q,hb,hq'])
  intro v
  unfold HomogeneousDiscriminant.squareDiscOrder
  dsimp only
  split
  · rename_i h
    have hν := globalInteger_coeffOrder_nonneg v (D.eval x)
    have hh : v∈D.exceptionalPlaces K ∨ 2≤coeffOrder v (algebraMap (𝓞 K) K (D.eval x)) := by
      change v∈D.exceptionalPlaces K ∨ 2≤(coeffOrder v (algebraMap (𝓞 K) K (D.eval x))).toNat at h
      rcases h with h|h
      · exact Or.inl h
      · right; omega
    have he := I.squareDiscOrder_le_bad_and_quotient hC x hx v (h6 v) hh
    exact_mod_cast (show ((coeffOrder v (algebraMap (𝓞 K) K (D.eval x))).toNat:ℤ)≤
      (D.badOrder x v:ℤ)+2*(q v:ℤ) by rw [Int.toNat_of_nonneg hν]; exact he)
  · omega

end IntegralInvariantDiscriminant
end SelmerRank
