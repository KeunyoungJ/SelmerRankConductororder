import SelmerRank.HigherSwanDifferentSum

/-! Discriminant order bounds the positive dyadic Swan conductor plus two. -/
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

theorem swan_dyadic_ogg (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (s : ℕ) (hs : 0 < s) (h : IsLocalSwan v W s)
    (C : VariableChange F) (ha : (C • W).HasAdditiveReduction (LocalIntegers v)) :
    2+(s:ℤ) ≤ completionOrder v (C • W).Δ := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  let : Normal F L := swan_division_normal v W
  let := ha.toIsMinimal
  have hΔ : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hW
  have h₁ : ∃ σ ∈ localLowerGroup v L 1, σ ≠ 1 := by
    by_contra hn
    push Not at hn
    exact hs.ne' (IsLocalSwan.unique v h (local_swan_unramified v W hW hn))
  obtain ⟨n,z,hn,hz,hz',ht,ht',he⟩ := swan_dyadic_last v W hv hW h₁
  have h₂ : z.val ∉ localLowerGroup v L (n+1) :=
    fun e => hz' (Subtype.ext (ht' _ (Nat.lt_succ_self _) _ e))
  have h₃ (i : I) (hi : i ≠ z) (hi' : i ≠ 1) : i.val ∉ localLowerGroup v L n :=
    fun e => (he _ e).elim (fun h' => hi' (Subtype.ext h')) (fun h' => hi (Subtype.ext h'))
  obtain ⟨k,hk,hsum⟩ := swan_different_sum v L n (ht' _ (Nat.lt_succ_self _))
  obtain ⟨x,y,hi,hx⟩ := swan_flex_coordinates v W hv hW C inferInstance z hz hz'
  obtain ⟨d,hd,hd'⟩ := swan_dyadic_delta_bound v L (C • W) inferInstance z n
    (ht _ le_rfl) h₂ h₃ k hk x y hi hx
  have hd₁ := swan_integral_delta_order v L (C • W) inferInstance hΔ _ d hd hd'
  rw [hsum] at hd₁
  obtain ⟨m,hm,hm'⟩ := (h.2.2.2.and (swan_dyadic_sum v W hv hW n z hz' ht ht')).exists
  have hsm : Nat.card I*s = 2*∑ j ∈ Finset.range n, Nat.card (localLowerGroup v L (j+1)) :=
    hm.symm.trans hm'
  have hpos : 0 < Nat.card I := h.2.1
  apply le_of_mul_le_mul_left _ (show 0 < (Nat.card I:ℤ) by omega)
  rw [mul_add,mul_comm _ (2:ℤ)]
  omega


structure DyadicConductorBoundInput (K : Type) [Field K] [NumberField K] : Prop where
  bound : ∀ (v : FinitePrime K), residueCharacteristic v = 2 →
    ∀ (W : WeierstrassCurve (LocalField v)), W.Δ ≠ 0 →
    ∀ (s : ℕ), 0 < s → IsLocalSwan v W s → 2+s ≤ localConductorBound v

theorem swan_dyadic_additive_of_bound (h : DyadicConductorBoundInput K) : DyadicAdditiveInput K :=
  ⟨fun v hv W hW s hs he C ha =>
    ⟨h.bound v hv W hW s hs he,swan_dyadic_ogg v W hv hW s hs he C ha⟩⟩

end SelmerRank.HigherRecord
