import SelmerRank.HigherSwanFourGain

/-! Cardinality and exponent bounds on the positive ramification groups. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
local notation "F" => LocalField v
local notation "L" => localDivisionField v W
local notation "I" => lowerSubgroup v L 0
local notation "GroupAt" => lowerSubgroup v L

theorem swan_dyadic_card (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (i : ℕ) (hi : 0 < i) : Nat.card (GroupAt i) ∣ 8 := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd := (Subgroup.card_dvd_of_le (local_lower_subgroup_le v L 0 i (Nat.zero_le _))).trans
    (swan_inertia_dvd v W hv hW)
  have hp : IsPGroup 2 (GroupAt i) := hv ▸ local_lower_p_group v L i hi
  obtain ⟨k,hk⟩ := hp.exists_card_eq
  rw [hk] at hd ⊢
  have hle : k ≤ 4 := by
    by_contra e
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ k by omega)
    have h' := Nat.le_of_dvd (by decide) hd
    omega
  revert hd
  interval_cases k <;> decide

theorem swan_dyadic_square (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (z : I) (hz : z^2 = 1) (hz' : z ≠ 1)
    (i : ℕ) (hi : 0 < i) (σ : I) (hσ : σ.val ∈ localLowerGroup v L i)
    (h₁ : σ ≠ 1) (h₂ : σ ≠ z) : σ^2 = z := by
  let a : GroupAt i := ⟨σ.val,hσ⟩
  have h : a^8 = 1 := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard a).trans
    (swan_dyadic_card v W hv hW i hi))
  have h' : σ^8 = 1 := Subtype.ext (congrArg (fun x : GroupAt i => x.val) h)
  apply swan_involution_single v W hv hW _ z _ _ hz hz'
  · rw [←pow_mul]
    exact swan_exclude_eight v W hv hW σ h'
  · intro e
    exact h₂ (swan_involution_single v W hv hW σ z e h₁ hz hz')

theorem swan_group_containment (i : ℕ) (s : Finset I)
    (h : ∀ σ : I, σ.val ∈ localLowerGroup v L i → σ ∈ s) :
    Nat.card (localLowerGroup v L i) ≤ s.card := by
  let f : GroupAt i → s := fun a =>
    ⟨⟨a.val,local_lower_subgroup_le v L 0 i (Nat.zero_le _) a.property⟩,h _ a.property⟩
  have hf : Function.Injective f := fun a b e =>
    Subtype.ext (congrArg (fun x : s => x.val.val) e)
  have hh := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α:=s),Fintype.card_coe] at hh
  exact hh


theorem swan_last_outside (s : Finset I) (n : ℕ)
    (hn : ∀ i : I, i.val ∈ localLowerGroup v L (n+1) → i ∈ s) :
    ∃ m : ℕ, m ≤ n ∧ (∀ i : I, i.val ∈ localLowerGroup v L (m+1) → i ∈ s) ∧
      (m = 0 ∨ ∃ i : I, i.val ∈ localLowerGroup v L m ∧ i ∉ s) := by
  have h : ∃ j, ∀ i : I, i.val ∈ localLowerGroup v L (j+1) → i ∈ s := ⟨n,hn⟩
  refine ⟨Nat.find h,Nat.find_min' h hn,Nat.find_spec h,?_⟩
  by_cases he : Nat.find h = 0
  · exact Or.inl he
  right
  have hm := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero he)] at hm
  push Not at hm
  exact hm


theorem swan_quaternion_outside (σ ρ z : I) (hz : z^2 = 1)
    (hσ : σ^2 = z) (h₁ : σ ≠ 1) (h₂ : σ ≠ z)
    (hρ : ρ ∉ ({1,z,σ,z*σ} : Finset I)) :
    σ ∉ ({1,z,ρ,z*ρ} : Finset I) ∧ σ*ρ ≠ 1 ∧ σ*ρ ≠ z := by
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hρ ⊢
  refine ⟨⟨h₁,h₂,Ne.symm hρ.2.2.1,?_⟩,?_,?_⟩
  · intro e
    exact hρ.2.2.2 (by rw [e,←mul_assoc,←pow_two,hz,one_mul])
  · intro e
    apply hρ.2.2.2
    apply mul_left_cancel (a:=σ)
    rw [e,←mul_assoc,show σ*z = z*σ by rw [←hσ,pow_two,mul_assoc],mul_assoc,←pow_two,hσ,←pow_two,hz]
  · intro e
    exact hρ.2.2.1 (mul_left_cancel (e.trans (show z = σ*σ by rw [←hσ,pow_two])))


theorem swan_dyadic_limits (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (n : ℕ) (z : I) (hz : z^2 = 1) (hz' : z ≠ 1)
    (ht : ∀ i, i ≤ n → z.val ∈ localLowerGroup v L i)
    (hn : ∀ σ ∈ localLowerGroup v L (n+1), σ = 1) :
    ∃ m u : ℕ, u ≤ m ∧ m ≤ n ∧
      (∀ j, m < j → Nat.card (localLowerGroup v L j) ≤ 2) ∧
      (∀ j, u < j → Nat.card (localLowerGroup v L j) ≤ 4) ∧
      2*m ≤ n ∧
      (n+m ≤ Nat.card I * (coeffOrder v (2:K)).toNat ∨
        2*n ≤ Nat.card I * (coeffOrder v (2:K)).toNat + 2*m) ∧
      (u = 0 ∨ 2*(u+m) ≤ Nat.card I * (coeffOrder v (2:K)).toNat) := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  let : Normal F L := swan_division_normal v W
  let s : Finset I := {1,z}
  have hz₀ : z.val ∉ localLowerGroup v L (n+1) := fun h => hz' (Subtype.ext (hn _ h))
  have hE := swan_involution_bound v L z hz hz' n (ht _ le_rfl)
  obtain ⟨m,hm,h₁,h₂⟩ := swan_last_outside v W s n fun i hi =>
    Finset.mem_insert.mpr (Or.inl (Subtype.ext (hn _ hi)))
  have h₂' (j : ℕ) (hj : m < j) : Nat.card (localLowerGroup v L j) ≤ 2 := by
    have h := swan_group_containment v W j s fun i hi => h₁ i (local_lower_subgroup_le v L _ _ hj hi)
    rw [show s.card = 2 from Finset.card_pair (Ne.symm hz')] at h
    exact h
  by_cases h₀ : m = 0
  · subst m
    exact ⟨0,0,le_rfl,hm,h₂',fun j hj => (h₂' j hj).trans (by decide),by omega,Or.inl (by omega),Or.inl rfl⟩
  obtain ⟨σ,hσ,hσ'⟩ := h₂.resolve_left h₀
  have hσ₁ : σ ≠ 1 := fun e => hσ' (by simp [s,e])
  have hσ₂ : σ ≠ z := fun e => hσ' (by simp [s,e])
  have hσ₃ : σ.val ∉ localLowerGroup v L (m+1) := fun e => hσ' (h₁ _ e)
  have hs := swan_dyadic_square v W hv hW z hz hz' m (by omega) σ hσ hσ₁ hσ₂
  let t : Finset I := {1,z,σ,z*σ}
  obtain ⟨u,hu,h₃,h₄⟩ := swan_last_outside v W t m fun i hi => by
    have he := h₁ i hi
    simp [s] at he
    simp [t]
    exact he.imp_right Or.inl
  refine ⟨m,u,hu,hm,h₂',?_,swan_square_bound v L σ z hs hz hz' m n hσ (ht _ le_rfl) hz₀,
    swan_cyclic_bound v L σ z hs hz hz' m n hσ hσ₃ (ht _ le_rfl) hz₀,?_⟩
  · intro j hj
    have h := swan_group_containment v W j t fun i hi => h₃ i (local_lower_subgroup_le v L _ _ hj hi)
    rw [show t.card = 4 from (swan_quaternion_set v L σ z hs hz hz').1] at h
    exact h
  · rcases h₄ with h | ⟨ρ,hρ,hρ'⟩
    · exact Or.inl h
    by_cases hu₀ : u = 0
    · exact Or.inl hu₀
    have hρ₁ : ρ ≠ 1 := fun e => hρ' (by simp [t,e])
    have hρ₂ : ρ ≠ z := fun e => hρ' (by simp [t,e])
    obtain ⟨hne,ha,hb⟩ := swan_quaternion_outside v W σ ρ z hz hs hσ₁ hσ₂ hρ'
    have hc : (σ*ρ).val ∈ localLowerGroup v L u :=
      (lowerSubgroup v L u).mul_mem (local_lower_subgroup_le v L u m hu hσ) hρ
    have hd := swan_dyadic_square v W hv hW z hz hz' u (by omega)
    exact Or.inr (swan_quaternion_bound v L σ ρ z hs (hd ρ hρ hρ₁ hρ₂) hz hz'
      (hd _ hc ha hb) hne m u hu hσ hρ (ht _ hm))

end SelmerRank.HigherRecord
