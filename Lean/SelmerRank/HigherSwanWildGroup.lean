import SelmerRank.HigherSwanGroup
import SelmerRank.HigherSwanTame

/-! Higher ramification groups have residue-characteristic power order. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve Filter
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : Type) [Field L] [Algebra (LocalField v) L] [FiniteDimensional (LocalField v) L]
local notation "F" => LocalField v

theorem local_lower_p_group (i : ℕ) (hi : 0 < i) :
    IsPGroup (residueCharacteristic v) (lowerSubgroup v L i) := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K F).injective
  let G := lowerSubgroup v L i
  have hp := residueCharacteristic_prime v
  apply (isPGroup_iff_primeFactors_card_subset hp.ne_zero).mpr
  intro r hr
  obtain ⟨hrp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have he : residueCharacteristic v = r := by
    by_contra hn
    let : Fact (Nat.Prime r) := ⟨hrp⟩
    obtain ⟨σ,hσ⟩ := exists_prime_orderOf_dvd_card' (G:=G) r hd
    have hu := local_prime_unit v r (mt (Nat.prime_dvd_prime_iff_eq hp hrp).mp hn)
    have ht : σ.val ^ r = 1 := by
      rw [← hσ]
      exact congrArg Subtype.val (pow_orderOf_eq_one σ)
    have h := local_lower_group_prime_to_order v L σ.val i hi σ.property r hu (fun x => by
      have ha : ∀ m : ℕ, σ.val^[m] x = (σ.val^m) x := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply',ih,pow_succ']; rfl
      rw [ha,ht]
      rfl)
    have h' : σ = 1 := Subtype.ext h
    rw [h',orderOf_one] at hσ
    exact hrp.ne_one hσ.symm
  rw [←he]
  exact hp.mem_primeFactors_self

variable (W : WeierstrassCurve (LocalField v))
local notation "D" => localDivisionField v W

omit [FiniteDimensional (LocalField v) L] in
theorem local_swan_unramified (hW : W.Δ ≠ 0)
    (h : ∀ σ ∈ localLowerGroup v D 1, σ = 1) : IsLocalSwan v W 0 := by
  let : FiniteDimensional F D := local_division_field_finite v W hW
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : Nonempty (localLowerGroup v D 0) := (local_lower_group_nonempty v W 0).to_subtype
  refine ⟨inferInstance,Nat.card_pos,local_fixed_torsion_size v W hW,Eventually.of_forall fun n => ?_⟩
  rw [mul_zero]
  apply Finset.sum_eq_zero
  intro j _
  exact local_swan_zero_at v W hW _ fun σ hσ => h σ (local_lower_subgroup_le v D 1 (j+1)
    (Nat.succ_pos j) hσ)

end SelmerRank.HigherRecord

