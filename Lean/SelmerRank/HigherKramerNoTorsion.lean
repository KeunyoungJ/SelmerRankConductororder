import SelmerRank.HigherKramerNonroot
import SelmerRank.HigherKramerTwistCard
import SelmerRank.HigherKramerUnramifiedNorm

/-! With no local cubic root, the norm index at a tame bad short
model is zero and the conductor plus discriminant order is even. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local instance kramerNoTorsionChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_nonroot_norm (d : Fˣ) (h : ∀ z : F, z^2 ≠ d.val)
    (x y : F) (hd : (localShort x y).Δ ≠ 0) (hn : ∀ t : F, t^3+x*t+y ≠ 0)
    (hv : (6:𝓞 K) ∉ v.asIdeal) :
    quadraticNormDimension d h (localShort x y) = 0 := by
  let W := localShort x y
  let : W.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hd)
  let S := {t : F // t^3+x*t+y = 0}
  let : IsEmpty S := ⟨fun t => hn _ t.property⟩
  let : Unique (Option S) := ⟨⟨none⟩,fun t => by cases t with
    | none => rfl
    | some z => exact isEmptyElim z⟩
  have hc : Nat.card (DivisionQuotient W.toAffine.Point 2) = 1 := by
    rw [(mattuck_division_card v (mattuck_direct K) _ _ (by decide)).2,Nat.cast_ofNat,
      local_order_two_eq_zero v hv,pow_zero,mul_one]
    simp only [two_nsmul]
    rw [show W = ⟨0,0,0,x,y⟩ from rfl,kramer_residue_card x y (by norm_num) hd]
    exact Nat.card_unique
  let : Subsingleton (DivisionQuotient W.toAffine.Point 2) := (Nat.card_eq_one_iff_unique.mp hc).1
  have h₁ (P : W.toAffine.Point) : ∃ Q, 2 • Q = P := by
    have he : (QuotientAddGroup.mk P : DivisionQuotient W.toAffine.Point 2) = 0 :=
      Subsingleton.elim _ _
    exact (QuotientAddGroup.eq_zero_iff P).mp he
  apply kramer_norm_zero v d h W
  intro P
  obtain ⟨Q,hQ⟩ := h₁ P
  exact ⟨finiteExtensionPointMap W Q,by rw [ellipticNorm_of_base,quadraticField_finrank,hQ]⟩

theorem kramer_nonroot_order (hC : LocalConductorInput K) (p : A × A)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (hp : localPrimitive v p)
    (hd : (localEquation v p).Δ ≠ 0) (hc : localConductorExponent v hC (localEquation v p) ≠ 0)
    (hn : ∀ t : F, t^3+(p.1:F)*t+(p.2:F) ≠ 0) :
    (localConductorExponent v hC (localEquation v p) : ZMod 2) +
      (completionOrder v (localEquation v p).Δ : ZMod 2) = 0 := by
  have hF : localForm v p ≠ 0 := by
    intro he
    rw [localEquation_disc,localDiscriminant,he,mul_zero] at hd
    exact hd rfl
  have h₁ := kramer_nonroot_disc v hv (p.1:F) (p.2:F) hn
  have h₂ := kramer_nonroot_bound v (p.1:F) (p.2:F) hn
  have h₃ : w (p.2:F) < 1 := by
    apply lt_of_le_of_ne p.2.property
    intro he
    have h := localConductor_tame_primitive hC v p hv hp hF
    have h' : localForm v p ∉ localResidueIdeal v 1 := by
      rw [mem_localResidueIdeal,show w (localForm v p:F) = _ from h₁,he,one_pow]
      rw [residueThreshold,←WithZero.exp_zero,WithZero.exp_le_exp]
      norm_num
    rw [ite_eq_right h'] at h
    exact hc h
  have h₄ : p.1 ∈ localResidueIdeal v 1 := by
    rw [localResidueIdeal_one]
    apply (Valuation.mem_maximalIdeal_iff (v:=w)).mpr
    by_contra! h
    exact ((pow_lt_one₀ zero_le h₃ (by decide : (2:ℕ) ≠ 0)).not_ge
      ((one_le_pow₀ h).trans h₂))
  have h₅ : localConductorExponent v hC (localEquation v p) = 2 := by
    rw [localConductor_tame_primitive hC v p hv hp hF,ite_eq_left h₄] at hc ⊢
    by_cases h : localForm v p ∈ localResidueIdeal v 1
    · exact ite_eq_left h
    · exact (hc (ite_eq_right h)).elim
  have h₆ : w (localEquation v p).Δ = w (p.2:F)^2 := by
    rw [localEquation_disc,localDiscriminant]
    change w (-(16:F)*(localForm v p:F)) = _
    rw [map_mul,(tameInvariant_unit v hv).2.2,one_mul]
    exact h₁
  rw [h₅,completionOrder,h₆,WithZero.log_pow]
  rw [nsmul_eq_mul,Int.cast_neg,Int.cast_mul,Nat.cast_ofNat,Int.cast_natCast,Nat.cast_ofNat,
    show (2:ZMod 2) = 0 by decide,zero_mul,neg_zero,zero_add]

end SelmerRank.HigherRecord

