import SelmerRank.HigherKramerTrivialParity

/-! The three two-torsion abscissae yield a square root of the discriminant in the integral closure. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve Filter
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
local notation "F" => LocalField v
local notation "L" => localDivisionField v W
local notation "I" => lowerSubgroup v L 0
local notation "U" => nonzeroLocalTorsion v W
local notation "act" => MonoidHom.comp (localTorsionPermutation v W) (Subgroup.subtype (lowerSubgroup v L 0))

theorem swan_trivial_delta (hv : residueCharacteristic v = 3) (hd : W.Δ ≠ 0)
    (hW : W.IsIntegral (LocalIntegers v))
    (hc : Nat.card I = 1) : 2 ∣ completionOrder v W.Δ := by
  let B := localExtensionIntegers v L
  let O := LocalIntegers v
  let : FiniteDimensional F L := local_division_field_finite v W hd
  let : Normal F L := swan_division_normal v W
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let : Algebra O L := ((algebraMap F L).comp (algebraMap O F)).toAlgebra
  let : IsScalarTower O F L := IsScalarTower.of_algebraMap_eq' rfl
  let := hW
  let V := W.integralModel O
  have he : V⁄L = W⁄L := by
    change V.map (algebraMap O L) = W.map (algebraMap F L)
    refine Eq.trans ?_ (congrArg (fun E : WeierstrassCurve F => E.map (algebraMap F L))
      (baseChange_integralModel_eq O W))
    change V.map (algebraMap O L) = (V.map (algebraMap O F)).map (algebraMap F L)
    rw [WeierstrassCurve.map_map,IsScalarTower.algebraMap_eq O F L]
  have hu : IsUnit (4:O) := by simpa using local_prime_unit v 4 (by rw [hv]; decide)
  obtain ⟨u,hu⟩ := hu
  have h₁ (P : U) : ∃ x : B, swanShiftT (W⁄L) x.val = 0 ∧
      (∃ y z : L, ∃ h : (W⁄L).toAffine.Nonsingular y z, P.val = .some y z h ∧ y = x.val) ∧
      ∀ Q : U, ∀ y z : L, ∀ h : (W⁄L).toAffine.Nonsingular y z,
        Q.val = .some y z h → y = x.val → Q = P := by
    obtain ⟨P,hp,hp'⟩ := P
    rw [auxiliaryPrime,ite_eq_right (by omega)] at hp
    cases P with
    | zero => exact (hp' rfl).elim
    | some x y h =>
      let : DecidableEq L := Classical.typeDecidableEq L
      have hp₀ : 2 • (Affine.Point.some x y h : (W⁄L).toAffine.Point) = 0 := by
        convert hp using 1
        congr 9
        all_goals exact Subsingleton.elim _ _
      have hr := swan_two_root (W⁄L) x y h hp₀
      have hi : x ∈ B := swan_two_integral V (u⁻¹).val (by rw [←hu,Units.mul_inv]) x (he.symm ▸ hr)
      refine ⟨⟨x,hi⟩,hr,⟨x,y,h,rfl,rfl⟩,?_⟩
      intro Q z t hz hq eq
      apply Subtype.ext
      rw [hq]
      by_contra hn
      have h₂ : auxiliaryPrime v • Q.val = 0 := by
        convert Q.property.1 using 1
        congr 9
        all_goals exact Subsingleton.elim _ _
      have hp₂ : auxiliaryPrime v = 2 := ite_eq_right (by omega)
      have h₂' := (congrArg (fun n : ℕ => n • Q.val) hp₂).symm.trans h₂
      rw [hq] at h₂'
      have hq₀ : 2 • (Affine.Point.some z t hz : (W⁄L).toAffine.Point) = 0 := h₂'
      exact swan_two_distinct (W⁄L) x y z t h hz hp₀ hq₀ (Ne.symm hn) eq
  choose r hr hq hq' using h₁
  have hi : Function.Injective r := by
    intro P Q e
    obtain ⟨x,y,hx,h,he⟩ := hq P
    exact hq' Q P x y hx h (by rw [←e]; exact he)
  have ht := local_nonzero_torsion_card v W hd
  rw [auxiliaryPrime,ite_eq_right (by omega)] at ht
  let : Finite U := Nat.finite_of_card_ne_zero (by rw [ht]; decide)
  let : Fintype U := Fintype.ofFinite _
  let e : Fin 3 ≃ U := Fintype.equivOfCardEq (by rw [Fintype.card_fin,←Nat.card_eq_fintype_card,ht]; decide)
  let x := r (e 0)
  let y := r (e 1)
  let z := r (e 2)
  have hxy : y.val ≠ x.val := fun h => (by decide : (1:Fin 3) ≠ 0) (e.injective (hi (Subtype.ext h)))
  have hxz : z.val ≠ x.val := fun h => (by decide : (2:Fin 3) ≠ 0) (e.injective (hi (Subtype.ext h)))
  have hyz : y.val ≠ z.val := fun h => (by decide : (1:Fin 3) ≠ 2) (e.injective (hi (Subtype.ext h)))
  apply swan_trivial_depth_parity v L W hW hd (4*((y-x)*(z-x)*(y-z))) _ hc
  rw [swan_three_discriminant (W⁄L) x.val y.val z.val (hr _) (hr _) (hr _) hxy hxz hyz]
  change ((4:B).val * ((y.val-x.val)*(z.val-x.val)*(y.val-z.val)))^2 = _
  rw [show (4:B).val = (4:L) from map_ofNat (Subring.subtype (localExtensionIntegers v L)) 4]
  ring

end SelmerRank.HigherRecord

