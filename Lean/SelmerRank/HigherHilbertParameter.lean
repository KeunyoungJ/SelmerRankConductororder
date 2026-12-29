import SelmerRank.HigherHilbertLevel
import SelmerRank.LocalIntegerCartan

/-! A coordinate on a quotient whose fibers are congruence balls
computes its relative index by a finite residue quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local notation "T" => residueThreshold

theorem hilbert_parameter_index {G : Type} [CommGroup G] (H J : Subgroup G)
    (m k : ℕ) (f : F → G)
    (hf : ∀ x, w x ≤ T m → f x ∈ J)
    (hs : ∀ a ∈ J, ∃ x, w x ≤ T m ∧ f x = a)
    (he : ∀ x y, w x ≤ T m → w y ≤ T m → (f x / f y ∈ H ↔ w (x-y) ≤ T (m+k))) :
    H.relIndex J = Nat.card (A ⧸ localResidueIdeal v k) := by
  let u := localUniformizerPow v m
  let P := localResidueIdeal v k
  let Q := H.subgroupOf J
  have hu (x : A) : w (u*x.val) ≤ T m := by
    rw [map_mul,localUniformizerPow_value]
    exact mul_le_of_le_one_right zero_le x.property
  let g : A → J ⧸ Q := fun x => QuotientGroup.mk ⟨f (u*x.val),hf _ (hu x)⟩
  have h (x y : A) : g x = g y ↔ Ideal.Quotient.mk P x = Ideal.Quotient.mk P y := by
    rw [Ideal.Quotient.eq]
    change QuotientGroup.mk (s:=Q) _ = QuotientGroup.mk _ ↔ w (x.val-y.val) ≤ T k
    rw [QuotientGroup.eq]
    change (f (u*x.val))⁻¹ * f (u*y.val) ∈ H ↔ _
    rw [mul_comm,←div_eq_mul_inv,he _ _ (hu y) (hu x),←mul_sub,map_mul,localUniformizerPow_value,
      ←residueThreshold_mul, mul_le_mul_iff_right₀ (show 0 < T m from WithZero.exp_pos),
      ←neg_sub,(w).map_neg]
  let j : A ⧸ P → J ⧸ Q := Quotient.lift g fun x y hxy =>
    (h x y).mpr (Quotient.sound hxy)
  have hj : Function.Bijective j := by
    constructor
    · intro a b e
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
      exact (h x y).mp e
    · intro a
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective Q a
      obtain ⟨y,hy,hy'⟩ := hs x.val x.property
      have h₀ := localUniformizerPow_nonzero v m
      let z : A := ⟨y/u,by
        change w (y/u) ≤ 1
        rw [map_div₀,localUniformizerPow_value]
        exact div_le_one_of_le₀ hy zero_le⟩
      refine ⟨Ideal.Quotient.mk _ z,?_⟩
      change g z = QuotientGroup.mk x
      have hx : f (u*z.val) = x.val := by
        change f (u*(y/u)) = x.val
        rw [mul_div_cancel₀ _ h₀,hy']
      exact congrArg (QuotientGroup.mk (s:=Q)) (Subtype.ext hx)
  exact Nat.card_congr (Equiv.ofBijective j hj).symm

theorem hilbert_level_index (m k : ℕ) (hm : 0 < m) :
    (hilbertLevel v (m+k) (by omega)).relIndex (hilbertLevel v m hm) =
      Nat.card (A ⧸ localResidueIdeal v k) := by
  have h (x : F) (hx : w x ≤ T m) : 1+x ≠ 0 := by
    intro h
    have ha := hilbert_one_near v m hm (1+x) (by rw [add_sub_cancel_left]; exact hx)
    rw [h,map_zero] at ha
    exact zero_ne_one ha
  let f (x : F) := if hx : w x ≤ T m then Units.mk0 _ (h x hx) else (1:Fˣ)
  have hval (x : F) (hx : w x ≤ T m) : (f x).val = 1+x := by unfold f; rw [dite_eq_left hx]; rfl
  apply hilbert_parameter_index v _ _ m k f
  · intro x hx
    change w ((f x).val-1) ≤ T m
    rwa [hval x hx,add_sub_cancel_left]
  · intro a ha
    change w (a.val-1) ≤ T m at ha
    exact ⟨_,ha,Units.ext (by rw [hval _ ha,add_sub_cancel])⟩
  · intro x y hx hy
    change w (((f x)/(f y)).val-1) ≤ T _ ↔ _
    have hy' := hilbert_one_near v m hm (1+y) (by rwa [add_sub_cancel_left])
    rw [Units.val_div_eq_div_val,hval _ hx,hval _ hy,show (1+x)/(1+y)-1=(x-y)/(1+y) by
      field_simp [h y hy]; ring,map_div₀,hy',div_one]
end SelmerRank.HigherRecord

