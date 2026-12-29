import SelmerRank.SieveEuler
import SelmerRank.SieveReindex
import SelmerRank.WildStratumPrecision

set_option autoImplicit false
noncomputable section
open NumberField Filter
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def sievePrecisionOffset (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (v : FinitePrime K) : ℕ :=
  if v ∈ wildPlaces K then Classical.choose (wildStratum_uniform_precision hC hS hP v) else 6

def sievePrecision (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (v : FinitePrime K) (j : ℕ) : ℕ :=
  j+sievePrecisionOffset hC hS hP v

theorem sievePrecision_congruent (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (v : FinitePrime K) (j : ℕ)
    (p q : LocalIntegers v × LocalIntegers v)
    (h : localPairCongruent v (sievePrecision hC hS hP v j) p q) :
    (if j = 0 then p ∉ localQuotientStratum hC v 0 else p ∈ localQuotientStratum hC v j) ↔
      (if j = 0 then q ∉ localQuotientStratum hC v 0 else q ∈ localQuotientStratum hC v j) := by
  have hst : p ∈ localQuotientStratum hC v j ↔ q ∈ localQuotientStratum hC v j := by
    by_cases hv : v ∈ wildPlaces K
    · have hh := Classical.choose_spec (wildStratum_uniform_precision hC hS hP v)
      exact (hh j p q (by simpa [sievePrecision,sievePrecisionOffset,hv] using h)).2
    · exact tameStratum_congruent hC v (by simpa [wildPlaces] using hv) j p q
        (by simpa [sievePrecision,sievePrecisionOffset,hv] using h)
  by_cases hj : j = 0
  · subst j
    simp [hst]
  · simp [hj,hst]

def sieveModulusOrder (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (a : LocalExponentList K) (v : FinitePrime K) : ℕ :=
  if hv : v ∈ a.1 then sievePrecision hC hS hP v (a.2 ⟨v,hv⟩) else 0

theorem sieveModulusOrder_cofinite (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (a : LocalExponentList K) :
    ∀ᶠ v in cofinite, sieveModulusOrder hC hS hP a v = 0 := by
  filter_upwards [(eventually_cofinite.mpr (by convert a.1.finite_toSet using 1; ext v; simp) :
    ∀ᶠ v in cofinite, v ∉ a.1)] with v hv
  simp [sieveModulusOrder,hv]

def sieveModulus (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (a : LocalExponentList K) : IntegralContent K :=
  integralIdealOfOrders (sieveModulusOrder hC hS hP a) (sieveModulusOrder_cofinite hC hS hP a)

theorem sieveModulus_norm (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (a : LocalExponentList K) :
    excessNorm (sieveModulus hC hS hP a) ≤
      (∏ v ∈ wildPlaces K, primeNorm v^(sievePrecisionOffset hC hS hP v)) * (signedSieveNorm a)^7 := by
  let f := sieveModulusOrder hC hS hP a
  let g (v : FinitePrime K) : ℤ := if v ∈ wildPlaces K then (sievePrecisionOffset hC hS hP v:ℤ) else 0
  let k (v : FinitePrime K) : ℤ := 7*(signedPositiveOrder a v+signedNegativeOrder a v:ℕ)
  have hg : ∀ᶠ v in cofinite, g v = 0 := by
    filter_upwards [(eventually_cofinite.mpr (by convert (wildPlaces K).finite_toSet using 1; ext v; simp) :
      ∀ᶠ v in cofinite, v ∉ wildPlaces K)] with v hv
    simp only [g,ite_eq_right hv]
  have hk : ∀ᶠ v in cofinite, k v = 0 := by
    filter_upwards [(signedOrders_cofinite a).1,(signedOrders_cofinite a).2] with v hv hw
    simp [k,hv,hw]
  have hle (v : FinitePrime K) : (f v:ℤ) ≤ g v+k v := by
    by_cases hv : v ∈ a.1
    · rw [show k v = 7*(signedLocalExponent (a.2 ⟨v,hv⟩):ℤ) by
        unfold k
        exact congrArg (fun n : ℕ => (7:ℤ)*(n:ℤ)) (by rw [signedSieveOrder_sum,dite_eq_left hv])]
      by_cases hw : v ∈ wildPlaces K
      · simp only [f,sieveModulusOrder,dite_eq_left hv,sievePrecision,g,ite_eq_left hw,Nat.cast_add]
        unfold signedLocalExponent
        omega
      · simp only [f,sieveModulusOrder,dite_eq_left hv,sievePrecision,sievePrecisionOffset,
          ite_eq_right hw,Nat.cast_add,Nat.cast_ofNat,g,zero_add]
        unfold signedLocalExponent
        omega
    · simp [f,sieveModulusOrder,hv,k]
      have hg0 : 0 ≤ g v := by unfold g; split_ifs <;> positivity
      positivity
  have he : orderProduct g = ∏ v ∈ wildPlaces K, primeNorm v^(sievePrecisionOffset hC hS hP v) := by
    rw [orderProduct_indicator]
    simp
  have he' : orderProduct k = (signedSieveNorm a)^7 := by
    rw [orderProduct_eq_prod _ a.1 (by intro v hv; simp [k,signedPositiveOrder,signedNegativeOrder,hv])]
    rw [← Finset.prod_attach a.1 (fun v => primeNorm v ^ k v)]
    unfold signedSieveNorm
    rw [← Finset.prod_pow]
    change (∏ v ∈ a.1.attach, primeNorm v.val ^ k v.val) =
      ∏ v ∈ a.1.attach, (primeNorm v.val^signedLocalExponent (a.2 v))^7
    apply Finset.prod_congr rfl
    intro v _
    rw [show k v.val = 7*(signedLocalExponent (a.2 v):ℤ) by
      unfold k
      exact congrArg (fun n : ℕ => (7:ℤ)*(n:ℤ)) (by rw [signedSieveOrder_sum,dite_eq_left v.property])]
    rw [mul_comm,zpow_mul,zpow_natCast]
    norm_num
  unfold excessNorm sieveModulus integralIdealOfOrders
  rw [idealOfOrders_norm _ (sieveModulusOrder_cofinite hC hS hP a),← he,← he',← orderProduct_add _ _ hg hk]
  exact orderProduct_mono _ _ ((sieveModulusOrder_cofinite hC hS hP a).mono fun v h => by simp [h])
    (by filter_upwards [hg,hk] with v hv hw; simp [hv,hw]) hle

end SelmerRank
