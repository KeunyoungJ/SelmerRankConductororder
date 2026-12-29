import SelmerRank.HigherSwanFiltration
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! The restriction of a local automorphism to the integral closure. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField nonZeroDivisors
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : Type) [Field L] [Algebra (LocalField v) L]
local notation "O" => LocalIntegers v
local notation "F" => LocalField v
local notation "B" => localExtensionIntegers v L

theorem local_integral_action (σ : L ≃ₐ[LocalField v] L) (x : B) : σ x.val ∈ B := by
  let : Algebra (LocalIntegers v) L :=
    ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  let : IsScalarTower (LocalIntegers v) (LocalField v) L := IsScalarTower.of_algebraMap_eq' rfl
  have hx : IsIntegral O x.val := x.property
  exact hx.map (σ.restrictScalars O)

def localIntegralMap (σ : L ≃ₐ[LocalField v] L) : B →+* B :=
  (σ.toRingEquiv.toRingHom.comp (B).subtype).codRestrict B (local_integral_action v L σ)

theorem local_integral_iterate (σ : L ≃ₐ[LocalField v] L) (n : ℕ) (x : B) :
    ((localIntegralMap v L σ)^[n] x).val = σ^[n] x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg σ ih

variable [FiniteDimensional (LocalField v) L]

theorem local_integral_noetherian : IsNoetherianRing B := by
  let : Algebra (LocalIntegers v) L :=
    ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  let : IsScalarTower (LocalIntegers v) (LocalField v) L := IsScalarTower.of_algebraMap_eq' rfl
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K F).injective
  exact integralClosure.isNoetherianRing (A:=LocalIntegers v) (K:=LocalField v) (L:=L)

theorem local_integral_fraction (y : L) :
    ∃ a b : B, b.val ≠ 0 ∧ y = a.val / b.val := by
  let : Algebra (LocalIntegers v) L :=
    ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  let : IsScalarTower (LocalIntegers v) (LocalField v) L := IsScalarTower.of_algebraMap_eq' rfl
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K F).injective
  let C := integralClosure O L
  let : IsFractionRing C L := IsIntegralClosure.isFractionRing_of_finite_extension O F L C
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A:=C) y
  exact ⟨a,b,fun h => nonZeroDivisors.ne_zero hb (Subtype.ext h),he.symm⟩


theorem local_lower_group_prime_to_order (σ : L ≃ₐ[LocalField v] L)
    (i : ℕ) (hi : 0 < i) (hσ : σ ∈ localLowerGroup v L i) (n : ℕ)
    (hn : IsUnit (n:LocalIntegers v)) (he : ∀ x, σ^[n] x = x) : σ = 1 := by
  let : IsNoetherianRing B := local_integral_noetherian v L
  let J := Ideal.jacobson (⊥ : Ideal B)
  have hJ : J ≠ ⊤ := fun h => bot_ne_top (Ideal.jacobson_eq_top_iff.mp h)
  have hv : ∀ x, localIntegralMap v L σ x - x ∈ J^2 := by
    intro x
    obtain ⟨y,hy,he'⟩ := hσ x
    have hw : localIntegralMap v L σ x - x = y := Subtype.ext he'.symm
    rw [hw]
    exact Ideal.pow_le_pow_right (by omega : 2 ≤ i+1) hy
  have hn' : IsUnit (n:B) := by
    let : Algebra (LocalIntegers v) L :=
      ((algebraMap F L).comp (algebraMap O F)).toAlgebra
    let f : O →+* B := algebraMap O (integralClosure O L)
    rw [←map_natCast f]
    exact hn.map f
  have hh : ∀ x, (localIntegralMap v L σ)^[n] x = x :=
    fun x => Subtype.ext ((local_integral_iterate v L σ n x).trans (he _))
  apply AlgEquiv.ext
  intro x
  obtain ⟨a,b,_,rfl⟩ := local_integral_fraction v L x
  have ha := congrArg Subtype.val (lower_group_prime_to_order J _ hJ hv n hn' hh a)
  have hb := congrArg Subtype.val (lower_group_prime_to_order J _ hJ hv n hn' hh b)
  change σ a.val = a.val at ha
  change σ b.val = b.val at hb
  rw [map_div₀,ha,hb]
  rfl


omit [FiniteDimensional (LocalField v) L] in
theorem tame_six_unit (hv : 5 ≤ residueCharacteristic v) : IsUnit (6:LocalIntegers v) := by
  rw [←IsLocalRing.residue_ne_zero_iff_isUnit,map_ofNat]
  intro hn
  have hd : residueCharacteristic v ∣ 6 :=
    (CharP.cast_eq_zero_iff (LocalResidue v) (residueCharacteristic v) 6).mp hn
  have hp := residueCharacteristic_prime v
  rcases hp.dvd_mul.mp (show residueCharacteristic v ∣ 2*3 from hd) with he|he
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp he
    omega

theorem local_lower_tame (hv : 5 ≤ residueCharacteristic v) (i : ℕ) (hi : 0 < i)
    (σ : L ≃ₐ[LocalField v] L) (hσ : σ ∈ localLowerGroup v L i)
    (he : ∀ x, σ^[6] x = x) : σ = 1 :=
  local_lower_group_prime_to_order v L σ i hi hσ 6 (tame_six_unit v hv) he

end SelmerRank.HigherRecord

