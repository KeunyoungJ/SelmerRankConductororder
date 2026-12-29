import SelmerRank.InertiaComparison

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

abbrev LocalResidue (v : FinitePrime K) := IsLocalRing.ResidueField (LocalIntegers v)

theorem residue_nat_eq_zero_iff (v : FinitePrime K) (m : ℕ) :
    (m : LocalResidue v) = 0 ↔ (m : 𝓞 K) ∈ v.asIdeal := by
  have h := IsLocalRing.residue_eq_zero_iff (m : LocalIntegers v)
  rw [map_natCast] at h
  rw [h, ← not_iff_not,IsLocalRing.notMem_maximalIdeal,
    adicCompletionIntegers.isUnit_iff_valued_eq_one]
  have he : ((m:LocalIntegers v) : LocalField v) =
      (algebraMap K (LocalField v)) (algebraMap (𝓞 K) K (m:𝓞 K)) := by
    simp
  rw [he]
  change localValuation v (algebraMap K (LocalField v) (algebraMap (𝓞 K) K (m:𝓞 K))) = 1 ↔ _
  rw [localValuation_algebraMap,valuation_eq_one_iff_notMem]

def residueCharacteristic (v : FinitePrime K) : ℕ := ringChar (LocalResidue v)

theorem residueCharacteristic_prime (v : FinitePrime K) : (residueCharacteristic v).Prime := by
  have hc := CharP.char_is_prime_or_zero (LocalResidue v) (residueCharacteristic v)
  rcases hc with h|h
  · exact h
  · have hn : (v.asIdeal.absNorm : LocalResidue v) = 0 :=
      (residue_nat_eq_zero_iff v _).mpr (Ideal.absNorm_mem _)
    have hd := ringChar.dvd hn
    change residueCharacteristic v ∣ _ at hd
    rw [h,zero_dvd_iff] at hd
    have := primeNorm_pos v
    unfold primeNorm at this
    exact (this.ne' (by exact_mod_cast hd)).elim

def auxiliaryPrime (v : FinitePrime K) : ℕ :=
  if residueCharacteristic v = 2 then 3 else 2

theorem auxiliaryPrime_spec (v : FinitePrime K) :
    (auxiliaryPrime v).Prime ∧ auxiliaryPrime v ≠ residueCharacteristic v := by
  by_cases h : residueCharacteristic v = 2
  · simp [auxiliaryPrime,h]
    decide
  · exact ⟨by simpa [auxiliaryPrime,h] using Nat.prime_two,by simpa [auxiliaryPrime,h] using Ne.symm h⟩

theorem residueCharacteristic_tame (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) :
    5 ≤ residueCharacteristic v := by
  have hp := residueCharacteristic_prime v
  by_contra! h
  have hh : residueCharacteristic v = 2 ∨ residueCharacteristic v = 3 := by
    interval_cases hchar : residueCharacteristic v <;> simp_all <;> norm_num at hp
  have hdiv : residueCharacteristic v ∣ 6 := hh.elim (fun h => h ▸ by decide) (fun h => h ▸ by decide)
  apply hv
  apply (residue_nat_eq_zero_iff v 6).mp
  exact (CharP.cast_eq_zero_iff (LocalResidue v) (residueCharacteristic v) 6).mpr hdiv

end SelmerRank
