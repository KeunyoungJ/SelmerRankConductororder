import SelmerRank.HigherSwanCommuting
import SelmerRank.HigherSwanPositive

/-! The dyadic Swan sum is divisible by the inertia order. -/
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
local notation "GroupAt" => lowerSubgroup v L

theorem swan_divisibility_arithmetic (h s : ℕ) (hd : h ∣ 24) (h₂ : 2 ∣ s)
    (h₄ : 4 ∣ h → 4 ∣ s) (h₃ : 3 ∣ h → 3 ∣ s) : h ∣ 2*s := by
  have hpos : 0 < h := Nat.pos_of_ne_zero (by intro he; rw [he] at hd; norm_num at hd)
  have hle := Nat.le_of_dvd (by decide) hd
  revert hd h₄ h₃
  interval_cases h <;> norm_num <;> omega

theorem swan_group_even (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (i : ℕ) (hi : 0 < i) (z : I) (hz' : z ≠ 1) (ht : z.val ∈ localLowerGroup v L i) :
    2 ∣ Nat.card (GroupAt i) := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  have hp : IsPGroup 2 (GroupAt i) := hv ▸ local_lower_p_group v L i hi
  apply hp.card_eq_or_dvd.resolve_left
  intro h
  have : Subsingleton (GroupAt i) := (Nat.card_eq_one_iff_unique.mp h).1
  exact hz' (Subtype.ext (congrArg (fun x : GroupAt i => x.val) (Subsingleton.elim ⟨z.val,ht⟩ 1)))

theorem swan_sum_three (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (n : ℕ) (z : I) (hz : z^2 = 1) (hz' : z ≠ 1)
    (ht : ∀ i, i ≤ n → z.val ∈ localLowerGroup v L i)
    (ht' : z.val ∉ localLowerGroup v L (n+1)) (h : 3 ∣ Nat.card I) :
    3 ∣ ∑ i ∈ Finset.range n, Nat.card (GroupAt (i+1)) := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨ρ,hρ⟩ := exists_prime_orderOf_dvd_card' (G:=I) 3 h
  have hρ' : ρ ≠ 1 := by intro e; rw [e,orderOf_one] at hρ; contradiction
  have hρ₃ : ρ^3 = 1 := by rw [←hρ,pow_orderOf_eq_one]
  apply swan_triple_sum (fun i => Nat.card (GroupAt i)) n
  · exact swan_tame_divides v L hv z ρ (swan_central v W hv hW z ρ hz hz')
      n (ht n le_rfl) ht' hρ₃ hρ'
  · exact fun i hi he => swan_commuting_mod v W hv hW ρ z hρ₃ hρ' hz hz' i hi (ht i he)

theorem swan_divisible (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (h : ∃ σ ∈ localLowerGroup v L 1, σ ≠ 1) :
    ∀ᶠ m : ℕ in atTop, Nat.card (localLowerGroup v L 0) ∣
      ∑ i ∈ Finset.range m, localSwanTerm v W (i+1) := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  obtain ⟨n,z,hn,hz,hz',ht,ht',_⟩ := swan_dyadic_last v W hv hW h
  have he : z.val ∉ localLowerGroup v L (n+1) :=
    fun hz₁ => hz' (Subtype.ext (ht' _ (Nat.lt_succ_self _) z.val hz₁))
  filter_upwards [swan_dyadic_sum v W hv hW n z hz' ht ht'] with m hm
  rw [hm]
  apply swan_divisibility_arithmetic (Nat.card I) _ (swan_inertia_dvd v W hv hW)
  · apply Finset.dvd_sum
    exact fun i hi => swan_group_even v W hv hW _ (Nat.succ_pos _) z hz' (ht _ (Finset.mem_range.mp hi))
  · intro h₄
    apply swan_pair_sum (fun i => Nat.card (GroupAt i)) n (swan_four_order v L hv h₄)
    · exact fun i hi he' => swan_group_even v W hv hW i hi z hz' (ht i he')
    · intro i hi _ hp
      change Nat.card (localLowerGroup v L i) = Nat.card (localLowerGroup v L (i+1))
      rw [swan_dyadic_equal_step v W hv hW n hn z hz hz' (ht n le_rfl) he i hi hp]
  · exact swan_sum_three v W hv hW n z hz hz' ht he


structure PositiveAdditiveInput (K : Type) [Field K] [NumberField K] : Prop where
  additive : ∀ (v : FinitePrime K), residueCharacteristic v < 5 →
    ∀ (W : WeierstrassCurve (LocalField v)), W.Δ ≠ 0 →
    ∀ (s : ℕ), 0 < s → IsLocalSwan v W s →
    ∀ C : VariableChange (LocalField v), (C • W).HasAdditiveReduction (LocalIntegers v) →
      2+s ≤ localConductorBound v ∧ 2+(s:ℤ) ≤ completionOrder v (C • W).Δ

theorem swan_positive_of_additive (h : PositiveAdditiveInput K) : PositiveSwanInput K :=
  ⟨fun v hv W hW => swan_divisible v W hv hW,h.additive⟩

end SelmerRank.HigherRecord
