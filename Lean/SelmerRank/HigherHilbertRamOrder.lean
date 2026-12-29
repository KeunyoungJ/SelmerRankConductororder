import SelmerRank.HigherHilbertLocalLift
import SelmerRank.CubicFixedDivisor

/-! Normalized orders at nonsplit finite places. -/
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

open CubicDivisor CubicIdealSeries
local notation "R" => ramified K L

theorem quadratic_ramification (w : R) : w.val.asIdeal.ramificationIdx (𝓞 K) = 2 := by
  let v := underPrime K w.val
  have hc := Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[K] L) v.asIdeal w.val.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.val.asIdeal (L ≃ₐ[K] L)] at hc
  have hdiv := Subgroup.card_subgroup_dvd_card (w.val.asIdeal.inertia (L ≃ₐ[K] L))
  rw [hc,IsGalois.card_aut_eq_finrank,quadraticField_finrank d h] at hdiv
  exact ((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left
    ((mem_ramified (K:=K) w.val).mp w.property)

theorem quadratic_ramified_fixed (w : R) : τ w.val = w.val := by
  let v := underPrime K w.val
  have hsum := (sum_ramification_inertia_primes (K:=QuadraticField d h) v).trans
    (quadraticField_finrank d h)
  by_contra hn
  have hw : w.val ∈ primesAbove v := (mem_primesAbove v w.val).mpr rfl
  have hu : τ w.val ∈ primesAbove v := (mem_primesAbove v _).mpr (transported_under σ _)
  have h' := Finset.sum_le_sum_of_subset_of_nonneg (s:={τ w.val,w.val})
    (t:=primesAbove (K:=QuadraticField d h) v)
    (f:=fun p => p.asIdeal.ramificationIdx (𝓞 K) * p.asIdeal.inertiaDeg (𝓞 K))
    (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hw)) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simpa using hn),Finset.sum_singleton,
    same_ramification _ _ (transported_under σ w.val),quadratic_ramification d h w] at h'
  have h₁ := Ideal.inertiaDeg_pos w.val.asIdeal (𝓞 K)
  have h₂ := Ideal.inertiaDeg_pos (τ w.val).asIdeal (𝓞 K)
  rw [hsum] at h'
  omega

include hσ in
theorem quadratic_ramified_nonsplit (w : R) :
    ∀ x : LocalField (underPrime K w.val), x^2 ≠ (finiteUnitsMap (underPrime K w.val) d).val := by
  intro x hx
  exact (quadratic_split_prime d h σ hσ w.val ⟨x,hx⟩) (quadratic_ramified_fixed d h σ w)

omit [NumberField K] in
theorem quadratic_order_transport (w : FinitePrime L) (x : Lˣ) :
    ordPrime L w (Units.map σ.toRingEquiv.toMonoidHom x) = ordPrime L (τ w) x := by
  have ht := transportedFinitePrime_valuation σ.toRingEquiv w x.val
  change (τ w).valuation L x.val = w.valuation L (Units.map σ.toRingEquiv.toMonoidHom x).val at ht
  rw [valuation_eq_exp_coeffOrder _ x.ne_zero,valuation_eq_exp_coeffOrder _
    (Units.map σ.toRingEquiv.toMonoidHom x).ne_zero,coeffOrder_unit,coeffOrder_unit,
    WithZero.exp_injective.eq_iff,neg_inj] at ht
  exact ht.symm

include hσ in
theorem quadratic_ramified_order (w : R) (x : Lˣ) :
    ordPrime L w.val x = ordPrime K (underPrime K w.val) (quadraticNormValue d h σ hσ x) := by
  have ht := base_order w.val (quadraticNormValue d h σ hσ x)
  rw [quadratic_norm_value,quadratic_ramification d h] at ht
  change ordPrime L w.val (x * Units.map σ.toRingEquiv.toMonoidHom x) = _ at ht
  rw [ordPrime_mul,quadratic_order_transport,quadratic_ramified_fixed d h σ w] at ht
  omega

theorem local_order_global (v : FinitePrime K) (x : Kˣ) :
    (localOrder v (finiteUnitsMap v x)).toAdd = ordPrime K v x := by
  change -(localValuation v (algebraMap K _ x.val)).log = _
  rw [localValuation_algebraMap_exp v x.ne_zero,coeffOrder_unit,WithZero.log_exp,neg_neg]

end SelmerRank.HigherRecord

