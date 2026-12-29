import SelmerRank.HigherSwanConstant

/-! Control of the wild conductor by the last jump in residue characteristic three. -/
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

theorem swan_positive_jump (hW : W.Δ ≠ 0) (s : ℕ) (hs : 0 < s) (h : IsLocalSwan v W s) :
    ∃ (m : ℕ) (σ : I), 0 < m ∧ σ ≠ 1 ∧ σ.val ∈ localLowerGroup v L m ∧
      ∀ g ∈ localLowerGroup v L (m+1), g = 1 := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  have h₁ : ∃ σ ∈ localLowerGroup v L 1, σ ≠ 1 := by
    by_contra hn
    push Not at hn
    exact hs.ne' (IsLocalSwan.unique v h (local_swan_unramified v W hW hn))
  obtain ⟨m,hm,⟨σ,hσ,hσ'⟩,hm'⟩ := swan_last_depth v L h₁
  exact ⟨m,⟨σ,local_lower_subgroup_le v L 0 m (Nat.zero_le _) hσ⟩,hm,
    fun e => hσ' (congrArg Subtype.val e),hσ,hm'⟩

theorem swan_three_group_card (hv : residueCharacteristic v = 3) (hW : W.Δ ≠ 0)
    (i : ℕ) (hi : 0 < i) : Nat.card (lowerSubgroup v L i) ≤ 3 := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd := local_three_size v W hW hv i
  obtain ⟨k,hk⟩ := (local_three_group v W hW hv i hi).exists_card_eq
  have hle := Nat.le_of_dvd (by decide) hd
  rw [hk] at hle ⊢
  have hk' : k ≤ 1 := by
    by_contra e
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ k by omega)
    omega
  exact Nat.pow_le_pow_right (by decide) hk'

theorem swan_three_sum_bound (hv : residueCharacteristic v = 3) (hW : W.Δ ≠ 0)
    (s : ℕ) (hs : IsLocalSwan v W s) (m : ℕ)
    (hm : ∀ σ ∈ localLowerGroup v L (m+1), σ = 1) : Nat.card I*s ≤ 6*m := by
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop m).and hs.2.2.2).exists
  change Nat.card (localLowerGroup v L 0)*s ≤ 6*m
  rw [←he,←Finset.sum_subset (Finset.range_mono hn : Finset.range m ⊆ Finset.range n)]
  · calc
      _ ≤ ∑ _i ∈ Finset.range m, 6 := by
        apply Finset.sum_le_sum
        intro i _
        unfold localSwanTerm
        apply le_trans (Nat.mul_le_mul (swan_three_group_card v W hv hW _ (Nat.succ_pos i))
          (Nat.sub_le 2 _))
        decide
      _ = 6*m := by simp [mul_comm]
  · intro i _ hi
    exact local_swan_zero_at v W hW _ fun σ hσ => hm σ (local_lower_subgroup_le v L _ _
      (Nat.succ_le_succ (by simpa [Finset.mem_range] using hi)) hσ)

theorem swan_three_conductor (hv : residueCharacteristic v = 3) (hW : W.Δ ≠ 0)
    (s : ℕ) (hs : 0 < s) (h : IsLocalSwan v W s) : 2+s ≤ localConductorBound v := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  let : Normal F L := swan_division_normal v W
  obtain ⟨m,σ,hm,hne,hσ,hm'⟩ := swan_positive_jump v W hW s hs h
  have h₃ : σ^3 = 1 := Subtype.ext (congrArg (fun x : lowerSubgroup v L m => x.val)
    (local_three_order v W hW hv m hm ⟨σ.val,hσ⟩))
  have hd := swan_order_three_bound v L σ h₃ m hσ
    (fun he => by
      have hz := hm' σ.val he
      exact hne (Subtype.ext hz))
  have hb := swan_three_sum_bound v W hv hW s h m hm'
  have he : s ≤ 3*(coeffOrder v (3:K)).toNat := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Nat.card I from h.2.1)
    rw [←mul_assoc,mul_comm (Nat.card I) 3,mul_assoc]
    omega
  unfold localConductorBound
  omega

end SelmerRank.HigherRecord
