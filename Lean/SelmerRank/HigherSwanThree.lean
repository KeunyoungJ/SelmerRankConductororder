import SelmerRank.HigherSwanGroup
import SelmerRank.HigherSwanPermutation
import SelmerRank.HigherSwanFixed

/-! In residue characteristic three, the nonzero wild terms are individually
multiples of the inertia cardinal. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve Filter
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
local notation "F" => LocalField v
local notation "p" => auxiliaryPrime v
local notation "L" => localDivisionField v W
local notation "U" => nonzeroLocalTorsion v W

theorem local_torsion_perm_injective : Function.Injective (localTorsionPermutation v W) := by
  intro a b h
  have he := local_torsion_perm_faithful v W (a/b) (by rw [map_div,h,div_self'])
  exact div_eq_one.mp he

theorem local_three_order (hW : W.Δ ≠ 0) (hv : residueCharacteristic v = 3) (i : ℕ)
    (hi : 0 < i) (σ : ↥(lowerSubgroup v (localDivisionField v W) i)) :
    σ^3 = 1 := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  have h₆ := local_torsion_two_order v W hW (by omega) σ.val
  have h₂ : (σ.val ^ 3)^2 = 1 := by rw [←pow_mul]; exact h₆
  have h := local_lower_group_prime_to_order v L (σ.val^3) i hi
    ((lowerSubgroup v L i).pow_mem σ.property 3) 2 (local_prime_unit v 2 (by rw [hv]; decide))
    (fun x => congrArg (fun f : L ≃ₐ[F] L => f x) h₂)
  exact Subtype.ext h

theorem local_three_group (hW : W.Δ ≠ 0) (hv : residueCharacteristic v = 3) (i : ℕ)
    (hi : 0 < i) : IsPGroup 3 (lowerSubgroup v L i) :=
  fun σ => ⟨1,by rw [pow_one]; exact local_three_order v W hW hv i hi σ⟩

theorem local_three_size (hW : W.Δ ≠ 0) (hv : residueCharacteristic v = 3) (i : ℕ) :
    Nat.card (lowerSubgroup v L i) ∣ 6 := by
  have hc := local_nonzero_torsion_card v W hW
  rw [auxiliaryPrime,ite_eq_right (by omega)] at hc
  let : Finite U := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  have hp : Nat.card (Equiv.Perm U) = 6 := by rw [Nat.card_perm,hc]; decide
  rw [←hp]
  exact Subgroup.card_dvd_of_injective ((localTorsionPermutation v W).comp (lowerSubgroup v L i).subtype)
    ((local_torsion_perm_injective v W).comp Subtype.val_injective)


theorem local_three_no_fixed (hW : W.Δ ≠ 0) (hv : residueCharacteristic v = 3) (i : ℕ)
    (hi : 0 < i) (h : ∃ σ ∈ localLowerGroup v L i, σ ≠ 1) :
    Nat.card (localFixedTorsion v W i) = 1 := by
  have hc := local_nonzero_torsion_card v W hW
  rw [auxiliaryPrime,ite_eq_right (by omega)] at hc
  let : Finite U := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  let M := lowerSubgroup v L i
  let act := (localTorsionPermutation v W).comp M.subtype
  let : MulAction M U := MulAction.compHom U act
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hG := local_three_group v W hW hv i hi
  have h₁ := hG.card_modEq_card_fixedPoints U
  let X := MulAction.fixedPoints M U
  have h₂ : Nat.card X ≤ Nat.card U := Nat.card_le_card_of_injective _ Subtype.val_injective
  have hz : ∀ x ∈ localFixedTorsion v W i, x = 0 := by
    intro x hx
    by_contra he
    let z : U := ⟨x,hx.1,he⟩
    have hf : z ∈ X := fun σ => Subtype.ext (hx.2 σ.val σ.property)
    let : Nonempty X := ⟨⟨z,hf⟩⟩
    have hp : 0 < Nat.card X := Nat.card_pos
    have hx₁ : Nat.card U ≡ Nat.card X [MOD 3] := h₁
    have he' : Nat.card U ≤ Nat.card X := by
      rw [hc] at hx₁ h₂ ⊢
      unfold Nat.ModEq at hx₁
      omega
    have hs := (show Function.Injective (fun a : X => a.val) from Subtype.val_injective).bijective_of_nat_card_le he'
    obtain ⟨σ,hσ,hσ'⟩ := h
    apply hσ'
    apply local_torsion_perm_faithful v W
    apply Equiv.ext
    intro a
    obtain ⟨b,rfl⟩ := hs.2 a
    exact b.property ⟨σ,hσ⟩
  let : Subsingleton (localFixedTorsion v W i) :=
    ⟨fun x y => Subtype.ext ((hz _ x.property).trans (hz _ y.property).symm)⟩
  let : Nonempty (localFixedTorsion v W i) := ⟨⟨0,by
    refine ⟨nsmul_zero _,fun σ _ => map_zero _⟩⟩⟩
  exact Nat.card_unique

theorem local_three_term (hW : W.Δ ≠ 0) (hv : residueCharacteristic v = 3) (i : ℕ)
    (hi : 0 < i) : Nat.card (localLowerGroup v L 0) ∣ localSwanTerm v W i := by
  by_cases h : ∀ σ ∈ localLowerGroup v L i, σ = 1
  · unfold localSwanTerm
    rw [local_fixed_full v W hW i h,Nat.log_pow (auxiliaryPrime_spec v).1.one_lt,Nat.sub_self,mul_zero]
    exact dvd_zero _
  unfold localSwanTerm
  rw [local_three_no_fixed v W hW hv i hi (by push Not at h; exact h),show Nat.log p 1 = 0 from by simp,Nat.sub_zero]
  have hd := local_three_size v W hW hv 0
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h₁ := (local_three_group v W hW hv i hi).card_eq_or_dvd
  have h₃ : 3 ∣ Nat.card (lowerSubgroup v L i) := h₁.resolve_left (fun he => by
    let : FiniteDimensional F L := local_division_field_finite v W hW
    let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K F).injective
    have h' := Nat.card_eq_one_iff_unique.mp he
    apply h
    intro σ hσ
    exact congrArg Subtype.val (h'.1.elim (⟨σ,hσ⟩ : lowerSubgroup v L i) 1))
  change Nat.card (lowerSubgroup v L 0) ∣ Nat.card (lowerSubgroup v L i) * 2
  exact hd.trans (mul_dvd_mul h₃ (dvd_refl 2))

theorem local_three_divisible (hW : W.Δ ≠ 0) (hv : residueCharacteristic v = 3) (n : ℕ) :
    Nat.card (localLowerGroup v L 0) ∣ ∑ i ∈ Finset.range n, localSwanTerm v W (i+1) :=
  Finset.dvd_sum fun i _ => local_three_term v W hW hv (i+1) (Nat.succ_pos i)

end SelmerRank.HigherRecord

