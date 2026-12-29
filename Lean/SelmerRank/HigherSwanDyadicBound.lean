import SelmerRank.HigherSwanFiltrationBound

/-! The conductor bound at dyadic places from the last jumps of the higher groups. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve Filter
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

theorem swan_interval_sum (n j c : ℕ) (hj : j ≤ n) :
    ∑ i ∈ Finset.range n, (if i < j then c else 0) = j*c := by
  rw [←Finset.sum_filter]
  have he : (Finset.range n).filter (· < j) = Finset.range j := by
    ext i
    simp
    omega
  rw [he]
  simp

theorem swan_group_sum_estimate (f : ℕ → ℕ) (n m u : ℕ) (hu : u ≤ m) (hm : m ≤ n)
    (h₂ : ∀ j, m < j → f j ≤ 2) (h₄ : ∀ j, u < j → f j ≤ 4)
    (h₈ : ∀ j, 0 < j → f j ≤ 8) :
    ∑ j ∈ Finset.range n, f (j+1) ≤ 2*n + 2*m + 4*u := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, (2 + (if j < m then 2 else 0) + (if j < u then 4 else 0)) := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs <;> first | exact h₈ _ (Nat.succ_pos _) | exact h₄ _ (by omega) |
        exact h₂ _ (by omega) | omega
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,swan_interval_sum _ _ _ hm,
        swan_interval_sum _ _ _ (hu.trans hm)]
      simp [mul_comm]

theorem swan_jump_estimate (n m u e : ℕ) (hu : u ≤ m) (hn : n ≤ e)
    (hm : 2*m ≤ n) (hc : n+m ≤ e ∨ 2*n ≤ e+2*m)
    (h : u = 0 ∨ 2*(u+m) ≤ e) : 2*n+2*m+4*u ≤ 3*e := by
  omega

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
local notation "F" => LocalField v
local notation "L" => localDivisionField v W
local notation "I" => lowerSubgroup v L 0

theorem swan_dyadic_conductor (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (s : ℕ) (hs : 0 < s) (h : IsLocalSwan v W s) : 2+s ≤ localConductorBound v := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  let : Normal F L := swan_division_normal v W
  have h₁ : ∃ σ ∈ localLowerGroup v L 1, σ ≠ 1 := by
    by_contra hn
    push Not at hn
    exact hs.ne' (IsLocalSwan.unique v h (local_swan_unramified v W hW hn))
  obtain ⟨n,z,hn,hz,hz',ht,ht',_⟩ := swan_dyadic_last v W hv hW h₁
  obtain ⟨m,u,hu,hm,h₂,h₄,he,hc,ha⟩ :=
    swan_dyadic_limits v W hv hW n z hz hz' ht (ht' _ (Nat.lt_succ_self _))
  have h₈ (j : ℕ) (hj : 0 < j) : Nat.card (localLowerGroup v L j) ≤ 8 :=
    Nat.le_of_dvd (by decide) (swan_dyadic_card v W hv hW j hj)
  have hsum := swan_group_sum_estimate _ n m u hu hm h₂ h₄ h₈
  have hE := swan_involution_bound v L z hz hz' n (ht _ le_rfl)
  have he' := swan_jump_estimate n m u _ hu hE he hc ha
  obtain ⟨k,hk,hk'⟩ := (h.2.2.2.and (swan_dyadic_sum v W hv hW n z hz' ht ht')).exists
  have hsm : Nat.card I*s = 2*∑ j ∈ Finset.range n, Nat.card (localLowerGroup v L (j+1)) :=
    hk.symm.trans hk'
  have hpos : 0 < Nat.card I := h.2.1
  have he₁ : s ≤ 6*(coeffOrder v (2:K)).toNat := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [←mul_assoc,mul_comm (Nat.card I) 6,mul_assoc]
    omega
  unfold localConductorBound
  omega

theorem swan_dyadic_input (K : Type) [Field K] [NumberField K] : DyadicConductorBoundInput K :=
  ⟨fun v hv W hW s hs h => swan_dyadic_conductor v W hv hW s hs h⟩


theorem swan_positive_direct (K : Type) [Field K] [NumberField K] : PositiveSwanInput K :=
  swan_positive_of_additive (swan_additive_of_dyadic (swan_dyadic_additive_of_bound (swan_dyadic_input K)))

theorem local_conductor_complete (K : Type) [Field K] [NumberField K] : LocalConductorInput K :=
  local_conductor_direct (wild_conductor_of_positive (swan_positive_direct K))

end SelmerRank.HigherRecord
