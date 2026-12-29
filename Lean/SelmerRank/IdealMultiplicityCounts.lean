import SelmerRank.IdealResidueCRT

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField IsDedekindDomain Filter
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem idealPrimeMultiplicity_count (I : NonzeroIntegralIdeal K) (v : FinitePrime K) :
    FractionalIdeal.count K v (I.val:NFFractionalIdeal K)=idealPrimeMultiplicity I v := by
  have he : I.val=idealOfOrders (idealPrimeMultiplicity I) :=
    (Ideal.finprod_heightOneSpectrum_factorization I.property).symm
  rw [he,idealOfOrders_count _ (idealPrimeMultiplicity_cofinite I)]

theorem idealPrimeMultiplicity_ofOrders (f : FinitePrime K→ℕ)
    (hf : ∀ᶠ v in cofinite,f v=0) (v : FinitePrime K) :
    idealPrimeMultiplicity ⟨idealOfOrders f,idealOfOrders_nonzero f hf⟩ v=f v := by
  have h : (idealPrimeMultiplicity ⟨idealOfOrders f,idealOfOrders_nonzero f hf⟩ v:ℤ)=f v := by
    rw [← idealPrimeMultiplicity_count]
    exact idealOfOrders_count f hf v
  exact_mod_cast h

theorem idealPrimeMultiplicity_le_of_dvd (I J : NonzeroIntegralIdeal K) (h : I.val∣J.val)
    (v : FinitePrime K) : idealPrimeMultiplicity I v ≤ idealPrimeMultiplicity J v := by
  have hh : (J.val:NFFractionalIdeal K)≤(I.val:NFFractionalIdeal K) :=
    (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr (Ideal.dvd_iff_le.mp h)
  have he := (fractionalIdeal_le_iff_counts (FractionalIdeal.coeIdeal_ne_zero.mpr J.property)
    (FractionalIdeal.coeIdeal_ne_zero.mpr I.property)).mp hh v
  rw [idealPrimeMultiplicity_count,idealPrimeMultiplicity_count] at he
  exact_mod_cast he

theorem globalInteger_mem_primePower_iff (v : FinitePrime K) (a : 𝓞 K) (ha : a≠0) (j : ℕ) :
    a∈v.asIdeal^j ↔ (j:ℤ)≤coeffOrder v (algebraMap (𝓞 K) K a) := by
  have hne : algebraMap (𝓞 K) K a≠0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr ha
  rw [← v.intValuation_le_pow_iff_mem,← v.valuation_of_algebraMap (K:=K),valuation_eq_exp_coeffOrder v hne,
    WithZero.exp_le_exp]
  omega

end SelmerRank
