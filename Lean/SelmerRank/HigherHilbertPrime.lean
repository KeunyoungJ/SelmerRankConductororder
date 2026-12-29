import SelmerRank.HigherHilbertLocalFactor
import SelmerRank.CubicFixedDivisor

/-! Prime orbits for a quadratic extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ x : K, x^2 ≠ d.val)
    [NumberField (QuadraticField d h)] (σ : QuadraticField d h ≃ₐ[K] QuadraticField d h) (hσ : σ ≠ 1)
local notation "L" => QuadraticField d h
local notation "τ" => transportedFinitePrime σ.toRingEquiv
local notation "r" => quadraticRoot d h
local notation "i" => algebraMap K L

omit [NumberField K] in
include hσ in
theorem quadratic_prime_twice (w : FinitePrime L) : τ (τ w) = w := by
  apply valuation_injective L
  ext x
  rw [transportedFinitePrime_valuation,transportedFinitePrime_valuation]
  exact congrArg (w.valuation L) (hilbert_involutive d h σ hσ x)

include hσ in
theorem quadratic_prime_orbit (w u : FinitePrime L) (hu : underPrime K u = underPrime K w) :
    u = w ∨ u = τ w := by
  let : u.asIdeal.LiesOver (underPrime K w).asIdeal :=
    hu ▸ inferInstanceAs (u.asIdeal.LiesOver (underPrime K u).asIdeal)
  obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (underPrime K w).asIdeal
    u.asIdeal w.asIdeal (L ≃ₐ[K] L)
  have he : transportedFinitePrime g.toRingEquiv w = u := by
    apply HeightOneSpectrum.ext
    change w.asIdeal.comap (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom = _
    rw [←hg]
    ext x
    exact Ideal.smul_mem_pointwise_smul_iff
  by_cases h₁ : g = 1
  · left
    rw [←he,h₁]
    apply valuation_injective L
    ext x
    rw [transportedFinitePrime_valuation]
    rfl
  have hg' : g = σ := AlgEquiv.coe_toAlgHom_injective
    (AdjoinRoot.algHom_ext ((quadraticRoot_aut_neg d h g h₁).trans
      (quadraticRoot_aut_neg d h σ hσ).symm))
  exact Or.inr (hg' ▸ he.symm)

include hσ in
theorem quadratic_prime_card (w : FinitePrime L) :
    (primesAbove (K:=L) (underPrime K w)).card = 2 ↔ τ w ≠ w := by
  have h : primesAbove (K:=L) (underPrime K w) = {τ w,w} := by
    ext u
    rw [mem_primesAbove,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨fun h' => (quadratic_prime_orbit d h σ hσ w u h').symm,
      fun h' => h'.elim (fun e => e ▸ CubicDivisor.transported_under σ w) (congrArg (underPrime K))⟩
  rw [h]
  by_cases h₁ : τ w = w
  · simp [h₁]
  · simp [h₁]

include hσ in
theorem quadratic_prime_split (w : FinitePrime L) (hw : τ w ≠ w) :
    ∃ y : LocalField (underPrime K w), y^2 = algebraMap K _ d.val := by
  let v := underPrime K w
  let V := w.valuation L
  have he : ¬ w.asIdeal ≤ (τ w).asIdeal := fun h' => hw (HeightOneSpectrum.ext
    ((w.isPrime.isMaximal w.ne_bot).eq_of_le (τ w).isPrime.ne_top h').symm)
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp he
  let x := algebraMap (𝓞 L) L z
  have hx : V x < 1 := by
    unfold V x
    rw [valuation_of_algebraMap]
    exact (w.intValuation_lt_one_iff_mem _).mpr hz
  have hy : V (σ x) = 1 := by
    change w.valuation L (σ.toRingEquiv x) = _
    rw [←transportedFinitePrime_valuation, valuation_of_algebraMap]
    exact ((τ w).intValuation_eq_one_iff_mem_primeCompl _).mpr hz'
  obtain ⟨a,b,ha,hb⟩ := hilbert_coordinates d h σ hσ x
  let c := i b * r
  have h₁ : V (2*c) = 1 := by
    rw [show 2*c = x - σ x by rw [hb,ha]; unfold c; ring]
    rw [V.map_sub_eq_of_lt_right (hx.trans_eq hy.symm),hy]
  have hb₀ : b ≠ 0 := by
    intro he'
    simp [c,he'] at h₁
  have h₂ : V (2^2 * i (d.val*b^2)) = 1 := by
    rw [show (2:L)^2 * i (d.val * b^2) = (2*c)^2 by
      unfold c; rw [map_mul,map_pow,←quadraticRoot_sq d h]; ring,map_pow,h₁,one_pow]
  have hb' : 0 < V (i (d.val*b^2)) :=
    V.pos_iff.mpr ((map_ne_zero_iff _ (i).injective).mpr (mul_ne_zero d.ne_zero (pow_ne_zero _ hb₀)))
  have h₃ : V (i (a^2/(d.val*b^2)-1)) < V (i (2:K)^2) := by
    rw [map_sub,map_div₀,map_one,div_sub_one ((map_ne_zero_iff _ (i).injective).mpr
      (mul_ne_zero d.ne_zero (pow_ne_zero _ hb₀))),map_div₀,div_lt_iff₀ hb',← map_mul,
      show i (2:K)^2 = (2:L)^2 by rw [map_ofNat],h₂]
    rw [show i (a^2)-i (d.val*b^2) = x * σ x by
      rw [hb,ha,map_mul,map_pow,map_pow,←quadraticRoot_sq d h]; ring,map_mul,hy,mul_one]
    exact hx
  have hh : localValuation v ((algebraMap K (LocalField v)) (a^2/(d.val*b^2))-1) <
      localValuation v (2:LocalField v)^2 := by
    rw [←map_one (algebraMap K (LocalField v)),←map_sub,localValuation_algebraMap,
      ←map_ofNat (algebraMap K (LocalField v)),←map_pow (localValuation v),←map_pow (algebraMap K (LocalField v)),localValuation_algebraMap]
    rw [←map_pow,←valuation_liesOver L v w,←valuation_liesOver L v w] at h₃
    exact lt_of_not_ge fun he' => h₃.not_ge (pow_le_pow_left₀ zero_le he' _)
  rw [hilbert_two_value,residueThreshold_pow] at hh
  have ht : localValuation v ((algebraMap K (LocalField v)) (a^2/(d.val*b^2))-1) ≤
      residueThreshold (2*localNatOrder v (2:LocalIntegers v)+1) := by
    rcases eq_or_ne (localValuation v ((algebraMap K (LocalField v)) (a^2/(d.val*b^2))-1)) 0 with h₀|h₀
    · rw [h₀]; exact zero_le
    rw [←WithZero.exp_log h₀,residueThreshold,WithZero.exp_le_exp]
    rw [←WithZero.exp_log h₀,residueThreshold,WithZero.exp_lt_exp] at hh
    omega
  obtain ⟨t,ht⟩ := square_of_close_one v _ ht
  let j := algebraMap K (LocalField v)
  have ht₀ : t ≠ 0 := by
    intro he'
    rw [he',zero_pow (by decide)] at ht
    rw [←ht,zero_sub,(localValuation v).map_neg,map_one] at hh
    exact hh.not_ge (by rw [residueThreshold,← WithZero.exp_zero,WithZero.exp_le_exp]; omega)
  have h₄ : j b ≠ 0 := (map_ne_zero_iff _ j.injective).mpr hb₀
  have h₅ : j d.val ≠ 0 := (map_ne_zero_iff _ j.injective).mpr d.ne_zero
  refine ⟨j a / (t*j b),?_⟩
  have h₆ : j a ≠ 0 := by
    intro hz
    apply pow_ne_zero 2 ht₀
    rw [ht,map_div₀,map_pow,show algebraMap K (LocalField v) a = 0 from hz,zero_pow (by decide),zero_div]
  change (j a / (t*j b))^2 = j d.val
  rw [div_pow,mul_pow,show t^2 = j (a^2/(d.val*b^2)) from ht,map_div₀,map_pow,map_mul,map_pow]
  field_simp

end SelmerRank.HigherRecord

