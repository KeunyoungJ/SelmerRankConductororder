import SelmerRank.CompletionExtensionFinite

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical

namespace SelmerRank
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (σ : K ≃+* L) (w : FinitePrime L)

def transportedFinitePrime : FinitePrime K :=
  HeightOneSpectrum.comap (RingOfIntegers.mapRingEquiv σ).toRingHom
    (RingOfIntegers.mapRingEquiv σ).surjective w

omit [NumberField K] [NumberField L] in
theorem transportedFinitePrime_pow (n : ℕ) :
    (transportedFinitePrime σ w).asIdeal^n =
      (w.asIdeal^n).comap (RingOfIntegers.mapRingEquiv σ).toRingHom := by
  let e := RingOfIntegers.mapRingEquiv σ
  have he := Ideal.map_comap_eq_self_of_equiv e w.asIdeal
  change (w.asIdeal.comap e.toRingHom)^n = (w.asIdeal^n).comap e.toRingHom
  rw [← Ideal.comap_map_of_bijective e.toRingHom e.bijective
    (I:=(w.asIdeal.comap e.toRingHom)^n),Ideal.map_pow]
  change ((Ideal.map e (Ideal.comap e w.asIdeal))^n).comap e.toRingHom = _
  rw [he]

theorem transportedFinitePrime_intValuation (x : 𝓞 K) :
    (transportedFinitePrime σ w).intValuation x =
      w.intValuation (RingOfIntegers.mapRingEquiv σ x) := by
  let v := transportedFinitePrime σ w
  let e := RingOfIntegers.mapRingEquiv σ
  by_cases hx : x=0
  · simp [hx]
  have hy : e x ≠ 0 := fun h => hx (e.injective (h.trans (map_zero e).symm))
  have h (n : ℕ) : v.intValuation x ≤ WithZero.exp (-(n:ℤ)) ↔
      w.intValuation (e x) ≤ WithZero.exp (-(n:ℤ)) := by
    rw [v.intValuation_le_pow_iff_mem,w.intValuation_le_pow_iff_mem,
      transportedFinitePrime_pow σ w n]
    rfl
  have hv := v.intValuation_eq_exp_neg_multiplicity hx
  have hw := w.intValuation_eq_exp_neg_multiplicity hy
  rw [hv,hw]
  apply congrArg WithZero.exp
  congr 1
  exact_mod_cast Nat.le_antisymm (by
    have hh := (h (multiplicity v.asIdeal (Ideal.span {x}))).mp (by rw [hv])
    rw [hw,WithZero.exp_le_exp] at hh
    omega) (by
    have hh := (h (multiplicity w.asIdeal (Ideal.span {e x}))).mpr (by rw [hw])
    rw [hv,WithZero.exp_le_exp] at hh
    omega)

theorem transportedFinitePrime_valuation (x : K) :
    (transportedFinitePrime σ w).valuation K x = w.valuation L (σ x) := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A:=𝓞 K) x
  rw [map_div₀,map_div₀,map_div₀]
  change (transportedFinitePrime σ w).valuation K (algebraMap (𝓞 K) K a) /
      (transportedFinitePrime σ w).valuation K (algebraMap (𝓞 K) K b) =
    w.valuation L (algebraMap (𝓞 L) L (RingOfIntegers.mapRingEquiv σ a)) /
      w.valuation L (algebraMap (𝓞 L) L (RingOfIntegers.mapRingEquiv σ b))
  rw [valuation_of_algebraMap,valuation_of_algebraMap,valuation_of_algebraMap,valuation_of_algebraMap,
    transportedFinitePrime_intValuation,transportedFinitePrime_intValuation]

end SelmerRank
