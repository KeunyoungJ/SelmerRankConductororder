import SelmerRank.HigherKramerThreeNormal
import SelmerRank.HigherKramerThreeSum

/-! For zero Swan conductor, inertia has order at most two at three. -/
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

theorem swan_three_tame (hv : residueCharacteristic v = 3) (hW : W.Δ ≠ 0)
    (h : IsLocalSwan v W 0) : Nat.card I ∣ 2 := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  have ht := local_three_size v W hW hv 0
  have hc : ¬3 ∣ Nat.card I := by
    intro hg
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨σ,hσ⟩ := exists_prime_orderOf_dvd_card' (G:=I) 3 hg
    have hn : σ ≠ 1 := fun e => by rw [e,orderOf_one] at hσ; contradiction
    have hw := swan_three_wild v L hv σ (by rw [←hσ,pow_orderOf_eq_one])
    obtain ⟨m,hm,⟨τ,hτ,hτ'⟩,hm'⟩ := swan_last_depth v L ⟨σ.val,hw,fun e => hn (Subtype.ext e)⟩
    let τ' : I := ⟨τ,local_lower_subgroup_le v L 0 m (Nat.zero_le _) hτ⟩
    have he := swan_three_sum v W hv hW 0 h m τ' (fun e => hτ' (congrArg Subtype.val e)) hτ hm'
    omega
  have h₁ : Nat.card I ≤ 6 := Nat.le_of_dvd (by decide) ht
  have h₂ : 0 < Nat.card I := h.2.1
  interval_cases h₃ : Nat.card I <;> simp_all

theorem swan_three_unique_fixed (hv : residueCharacteristic v = 3) (hW : W.Δ ≠ 0)
    (h : IsLocalSwan v W 0) (σ : I) (hn : σ ≠ 1) :
    ∃! P : U, act σ P = P := by
  have hcard := local_nonzero_torsion_card v W hW
  rw [auxiliaryPrime,ite_eq_right (by omega)] at hcard
  let : Finite U := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  let : Fintype U := Fintype.ofFinite _
  let g := act σ
  have hg : g ≠ 1 := fun e => hn (Subtype.ext (local_torsion_perm_faithful v W σ.val e))
  have he : g^2 = 1 := by
    rw [show g = act σ from rfl,←map_pow,orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_natCard σ).trans (swan_three_tame v W hv hW h)),map_one]
  have h₁ := Equiv.Perm.two_dvd_card_support he
  have h₂ := Equiv.Perm.sum_cycleType_le g
  rw [Equiv.Perm.sum_cycleType,←Nat.card_eq_fintype_card,hcard] at h₂
  have h₃ : 0 < g.support.card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (mt Equiv.Perm.support_eq_empty_iff.mp hg))
  have h₄ := Equiv.Perm.card_fixedPoints g
  rw [Equiv.Perm.sum_cycleType,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,hcard] at h₄
  obtain ⟨h₅,⟨p⟩⟩ := Nat.card_eq_one_iff_unique.mp (show Nat.card (Function.fixedPoints g) = 1 by omega)
  exact ⟨p.val,p.property,fun q hq => congrArg Subtype.val (h₅.elim ⟨q,hq⟩ p)⟩

end SelmerRank.HigherRecord

