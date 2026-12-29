import SelmerRank.QuarticConductorPair

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open Matrix NumberField MeasureTheory Set Filter
open scoped Classical NumberField BigOperators ENNReal

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


variable (a : IntegralContent K) (v : FinitePrime K)

theorem quarticConductorPair_congruent
    {x y : Fin 5 → LocalIntegers v} {p q : LocalIntegers v × LocalIntegers v}
    (hx : quarticConductorPair a v x p) (hy : quarticConductorPair a v y q)
    (m n : ℕ)
    (hm : n + 6*(contentAt a v).toNat + localNatOrder v 48 + localNatOrder v 1728 ≤ m)
    (he : localVectorCongruent v x y m) :
    localPairCongruent v n p q := by
  let d := (contentAt a v).toNat
  let z := localUniformizerPow v d
  let f := quarticLocalVectorModel v x
  let h := quarticLocalVectorModel v y
  have hc : f.LocalCongruent v h m := by
    intro i
    change localValuation v (f.coeffs i - h.coeffs i) ≤ _
    simp only [f,h,quarticLocalVectorModel,BinaryQuartic.coeffs_ofCoeffs,Function.comp_apply]
    exact he i
  obtain ⟨h₁,h₂⟩ := quarticCongruent_normalized v f h
    (quarticLocalVectorModel_integral v x) (quarticLocalVectorModel_integral v y)
    m (n+6*d) (by omega) (by omega) hc
  have hpx := (quarticConductorPair_iff a v x p).mp hx
  have hqy := (quarticConductorPair_iff a v y q).mp hy
  rw [quarticPairDilation_apply] at hpx hqy
  have hA : f.normalizedA = z^4 * (p.1:LocalField v) := congrFun hpx 0
  have hA' : h.normalizedA = z^4 * (q.1:LocalField v) := congrFun hqy 0
  have hB : f.normalizedB = z^6 * (p.2:LocalField v) := congrFun hpx 1
  have hB' : h.normalizedB = z^6 * (q.2:LocalField v) := congrFun hqy 1
  have hz : localValuation v z = residueThreshold d := localUniformizerPow_value v d
  have h4 : 0 < residueThreshold (4*d) := zero_lt_iff.mpr WithZero.exp_ne_zero
  have h6 : 0 < residueThreshold (6*d) := zero_lt_iff.mpr WithZero.exp_ne_zero
  rw [hA,hA',←mul_sub,map_mul,map_pow,hz,residueThreshold_pow] at h₁
  rw [hB,hB',←mul_sub,map_mul,map_pow,hz,residueThreshold_pow] at h₂
  constructor
  · rw [mem_localResidueIdeal,←mul_le_mul_iff_right₀ h4,residueThreshold_mul]
    exact h₁.trans (residueThreshold_antitone (by omega))
  · rw [mem_localResidueIdeal,←mul_le_mul_iff_right₀ h6,residueThreshold_mul]
    exact h₂.trans (residueThreshold_antitone (by omega))

variable (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC)

def quarticConductorLoss : ℕ :=
  sievePrecisionOffset hC hS hP v + 6*(contentAt a v).toNat + localNatOrder v 48 + localNatOrder v 1728

theorem quarticConductorLoss_bounded :
    ∃ M : ℕ, ∀ v : FinitePrime K, quarticConductorLoss a v hC hS hP ≤ M := by
  let f := sievePrecisionOffset hC hS hP
  obtain ⟨L,hL⟩ := cofinite_natBound (fun v => (contentAt a v).toNat)
    ((contentAt_cofinite a).mono fun v hv => by simp [hv])
  obtain ⟨D,hD⟩ := cofinite_natBound (fun v : FinitePrime K => localNatOrder v 48)
    (localNatOrder_natCast_cofinite (K:=K) 48 (by decide))
  obtain ⟨E,hE⟩ := cofinite_natBound (fun v : FinitePrime K => localNatOrder v 1728)
    (localNatOrder_natCast_cofinite (K:=K) 1728 (by decide))
  refine ⟨max 6 ((wildPlaces K).sup f) + 6*L + D + E, fun v => ?_⟩
  have hb : f v ≤ max 6 ((wildPlaces K).sup f) := by
    by_cases hv : v ∈ wildPlaces K
    · exact (Finset.le_sup (f:=f) hv).trans (le_max_right _ _)
    · simpa only [f,sievePrecisionOffset,ite_eq_right hv] using (le_max_left 6 ((wildPlaces K).sup f))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb (Nat.mul_le_mul_left 6 (hL v))) (hD v)) (hE v)

/-- One precision constant controls both the genuine finite orbital weight
and the primitive quotient exponent at all selected places. -/
def quarticConductorPrecision : ℕ :=
  max (quarticBodyPrecision a) (quarticConductorLoss_bounded a hC hS hP).choose

theorem quarticConductorPrecision_ge :
    quarticBodyPrecision a ≤ quarticConductorPrecision a hC hS hP := le_max_left _ _

theorem quarticConductorPair_stratum (c : ℕ) (hc : quarticConductorPrecision a hC hS hP ≤ c)
    {x y : Fin 5 → LocalIntegers v} {p q : LocalIntegers v × LocalIntegers v}
    (hx : quarticConductorPair a v x p) (hy : quarticConductorPair a v y q)
    (hp : p ∈ localGoodPair v) (hn : quarticDeltaStarData.eval x ≠ 0)
    (he : localVectorCongruent v x y (c*(1+localNatOrder v (quarticDeltaStarData.eval x)))) :
    q ∈ localQuotientStratum hC v (localQuotientOrder hC v p) := by
  let j := localQuotientOrder hC v p
  let ν := localNatOrder v (quarticDeltaStarData.eval x)
  have hν : j ≤ ν := by
    have h := quarticConductorPair_order a v hx hn hp
    unfold j localQuotientOrder ν
    omega
  have hL : quarticConductorLoss a v hC hS hP ≤ c :=
    ((quarticConductorLoss_bounded a hC hS hP).choose_spec v).trans ((le_max_right _ _).trans hc)
  have hc' : 1 ≤ c := (quarticBodyPrecision_pos a).trans_le
    ((quarticConductorPrecision_ge a hC hS hP).trans hc)
  have hm : j + quarticConductorLoss a v hC hS hP ≤ c*(1+ν) := by
    rw [Nat.mul_add,Nat.mul_one,add_comm c]
    exact Nat.add_le_add (hν.trans (by simpa only [one_mul] using Nat.mul_le_mul_right ν hc')) hL
  have hpair := quarticConductorPair_congruent a v hx hy _ (sievePrecision hC hS hP v j)
    (by simpa only [sievePrecision,quarticConductorLoss,add_assoc] using hm) he
  have ht : p ∈ localQuotientStratum hC v j := ⟨hp.1,hp.2,rfl⟩
  have hs := sievePrecision_congruent hC hS hP v j p q hpair
  by_cases hj : j = 0
  · rw [ite_eq_left hj,ite_eq_left hj,not_iff_not] at hs
    change q ∈ localQuotientStratum hC v j
    rw [hj] at ht ⊢
    exact hs.mp ht
  · rw [ite_eq_right hj,ite_eq_right hj] at hs
    exact hs.mp ht

end SelmerRank.QuarticPoint
