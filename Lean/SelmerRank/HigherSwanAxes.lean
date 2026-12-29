import SelmerRank.HigherSwanSum
import SelmerRank.HigherSwanThree

/-! A nonidentity inertia element fixing a nonzero 3-torsion point
can fix only that point and its negative among the eight points. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

theorem swan_three_axis {A : Type} [AddCommGroup A] (H : AddSubgroup A)
    (hH : Nat.card H ∣ 9) (P Q : A) (hp : P ∈ H) (hq : Q ∈ H)
    (hp₀ : P ≠ 0) (hq₀ : Q ≠ 0) (hp₃ : 3 • P = 0)
    (hne : Q ≠ P) (hne' : Q ≠ -P) : Nat.card H = 9 := by
  let : Finite H := Nat.finite_of_card_ne_zero (by intro h; rw [h] at hH; norm_num at hH)
  have hn : P ≠ -P := by
    intro e
    apply hp₀
    have h₂ : 2 • P = 0 := by rw [two_nsmul,←eq_neg_iff_add_eq_zero]; exact e
    rw [show (3:ℕ) = 2+1 from rfl,add_nsmul,h₂,one_nsmul,zero_add] at hp₃
    exact hp₃
  have hi : 4 ≤ Nat.card H := by
    let f : Fin 4 → H := ![0,⟨P,hp⟩,⟨-P,H.neg_mem hp⟩,⟨Q,hq⟩]
    have hf : Function.Injective f := by
      intro i j hij
      have e := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> simp [f] at e ⊢ <;> grind
    simpa using Nat.card_le_card_of_injective f hf
  have hle := Nat.le_of_dvd (by decide) hH
  clear this
  revert hH
  generalize Nat.card H = m at *
  interval_cases m <;> norm_num

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
local notation "F" => LocalField v
local notation "L" => localDivisionField v W
local notation "U" => nonzeroLocalTorsion v W
local notation "I" => lowerSubgroup v L 0

theorem swan_axis_fixed (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (σ : L ≃ₐ[F] L) (P Q : U) (hp : localTorsionPermutation v W σ P = P)
    (hq : localTorsionPermutation v W σ Q = Q) (hne : Q ≠ P) (hne' : Q.val ≠ -P.val) :
    σ = 1 := by
  let A := (W⁄L).toAffine.Point
  let g : A →+ A := Affine.Point.map (W':=W.toAffine) σ.toAlgHom
  let B := killedSubgroup A (auxiliaryPrime v)
  let H := B ⊓ (g - AddMonoidHom.id A).ker
  have hb : Nat.card B = 9 := by
    rw [show Nat.card B = auxiliaryPrime v ^ 2 from local_division_torsion_card v W hW,
      auxiliaryPrime,ite_eq_left hv]
    rfl
  have hd := AddSubgroup.card_dvd_of_le (show H ≤ B from inf_le_left)
  rw [hb] at hd
  have hc : Nat.card H = 9 := by
    apply swan_three_axis H hd P.val Q.val
    · exact ⟨P.property.1,sub_eq_zero.mpr (congrArg Subtype.val hp)⟩
    · exact ⟨Q.property.1,sub_eq_zero.mpr (congrArg Subtype.val hq)⟩
    · exact P.property.2
    · exact Q.property.2
    · rw [←show auxiliaryPrime v = 3 from ite_eq_left hv]
      exact P.property.1
    · exact fun e => hne (Subtype.ext e)
    · exact hne'
  let : Finite B := Nat.finite_of_card_ne_zero (by rw [hb]; decide)
  let f : H → B := fun x => ⟨x.val,x.property.1⟩
  have hf : Function.Injective f := fun x y e => Subtype.ext (congrArg (fun a : B => a.val) e)
  have hs := hf.bijective_of_nat_card_le (by rw [hc,hb])
  apply local_torsion_action_fixed v W
  intro x hx
  obtain ⟨y,hy⟩ := hs.2 ⟨x,hx⟩
  have he : g y.val = y.val := sub_eq_zero.mp y.property.2
  have e : y.val = x := congrArg Subtype.val hy
  exact e ▸ he

end SelmerRank.HigherRecord
