import SelmerRank.HigherSwanThreeDelta

/-! The discriminant bound at residue characteristic three. -/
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
local notation "U" => nonzeroLocalTorsion v W
local notation "act" => MonoidHom.comp (localTorsionPermutation v W) (Subgroup.subtype (lowerSubgroup v L 0))

theorem swan_three_choice (hv : residueCharacteristic v = 3) (hW : W.Δ ≠ 0)
    (σ : I) (hσ : σ^3 = 1) (hn : σ ≠ 1) :
    ∃ (P : U) (ρ : I), act σ P ≠ P ∧ act ρ P = P ∧
      (Nat.card I = 3 ∨ Nat.card I = 6 ∧ ρ ≠ 1) := by
  obtain ⟨P,hp⟩ := swan_three_moved v W σ hn
  rcases swan_three_inertia v W hv hW σ hσ hn with h | h
  · exact ⟨P,1,hp,by rw [map_one]; rfl,Or.inl h⟩
  · obtain ⟨ρ,hρ,he⟩ := swan_three_stabilizer v W hv hW P h
    exact ⟨P,ρ,hp,he,Or.inr ⟨h,hρ⟩⟩

theorem swan_three_depth (hv : residueCharacteristic v = 3) (hW : W.Δ ≠ 0)
    (m : ℕ) (σ : I) (hσ : σ^3 = 1) (hn : σ ≠ 1) (hm : σ.val ∈ localLowerGroup v L m)
    (C : VariableChange F) (ha : (C • W).IsIntegral (LocalIntegers v)) :
    (6*m+2*Nat.card I : ℤ) ≤ (Nat.card I:ℤ)*completionOrder v (C • W).Δ := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  let : Normal F L := swan_division_normal v W
  obtain ⟨P,ρ,hp,hf,hc⟩ := swan_three_choice v W hv hW σ hσ hn
  obtain ⟨Q,hq,hq₁,hq₂⟩ := swan_three_changed v W hv hW σ ρ P hp hf C
  obtain ⟨x,hr,hx,hx'⟩ := swan_three_root v L hv (C • W) ha σ ρ Q hq hq₁ hq₂
  have hg := swan_three_gap v L σ ρ m hm x (Subtype.ext hx') hc
  obtain ⟨d,hd,hd'⟩ := swan_three_delta v L (C • W) σ hσ x hx hr _ hg
  have hΔ : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hW
  have he := swan_integral_delta_order v L (C • W) ha hΔ _ d hd hd'
  have hcard : Nat.card I = 3 ∨ Nat.card I = 6 := swan_three_inertia v W hv hW σ hσ hn
  omega

theorem swan_three_ogg (hv : residueCharacteristic v = 3) (hW : W.Δ ≠ 0)
    (s : ℕ) (hs : 0 < s) (h : IsLocalSwan v W s)
    (C : VariableChange F) (ha : (C • W).HasAdditiveReduction (LocalIntegers v)) :
    2+(s:ℤ) ≤ completionOrder v (C • W).Δ := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  obtain ⟨m,σ,hm,hne,hσ,hm'⟩ := swan_positive_jump v W hW s hs h
  have h₃ : σ^3 = 1 := Subtype.ext (congrArg (fun x : lowerSubgroup v L m => x.val)
    (local_three_order v W hW hv m hm ⟨σ.val,hσ⟩))
  let := ha.toIsMinimal
  have h₁ := swan_three_depth v W hv hW m σ h₃ hne hσ C inferInstance
  have h₂ := swan_three_sum_bound v W hv hW s h m hm'
  have hpos : 0 < Nat.card I := h.2.1
  apply le_of_mul_le_mul_left _ (show 0 < (Nat.card I:ℤ) by omega)
  rw [mul_add,mul_comm _ (2:ℤ)]
  omega


structure DyadicAdditiveInput (K : Type) [Field K] [NumberField K] : Prop where
  additive : ∀ (v : FinitePrime K), residueCharacteristic v = 2 →
    ∀ (W : WeierstrassCurve (LocalField v)), W.Δ ≠ 0 →
    ∀ (s : ℕ), 0 < s → IsLocalSwan v W s →
    ∀ C : VariableChange (LocalField v), (C • W).HasAdditiveReduction (LocalIntegers v) →
      2+s ≤ localConductorBound v ∧ 2+(s:ℤ) ≤ completionOrder v (C • W).Δ

theorem swan_additive_of_dyadic (h : DyadicAdditiveInput K) : PositiveAdditiveInput K := by
  constructor
  intro v hv W hW s hs he C ha
  have hp := residueCharacteristic_prime v
  have hr : residueCharacteristic v = 2 ∨ residueCharacteristic v = 3 := by
    have hl := hp.two_le
    revert hp
    generalize residueCharacteristic v = p at *
    interval_cases p <;> norm_num
  rcases hr with hv' | hv'
  · exact h.additive v hv' W hW s hs he C ha
  · exact ⟨swan_three_conductor v W hv' hW s hs he,swan_three_ogg v W hv' hW s hs he C ha⟩

end SelmerRank.HigherRecord
