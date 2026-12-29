import SelmerRank.HigherMattuckParameter
import SelmerRank.LocalDensityBounds

/-! Compact balls and shrinking powers for the valuation of a local
integer ring, expressed in its canonical value group. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local notation "L" => LocalField v
local notation "w" => ValuationSubring.valuation (LocalIntegers v)

theorem formal_small_integer : ∃ m : ℕ, 0 < w (m:L) ∧ w (m:L) < 1 := by
  let : Fintype (LocalResidue v) := Fintype.ofFinite _
  let m := Fintype.card (LocalResidue v)
  have hm : m ≠ 0 := Fintype.card_pos.ne'
  have he : IsLocalRing.residue A (m:A) = 0 := by rw [map_natCast]; exact FiniteField.cast_card_eq_zero _
  refine ⟨m,(w).pos_iff.mpr ?_,?_⟩
  · rw [←map_natCast (A).subtype]
    exact fun h => localNatCast_ne_zero v hm (Subtype.ext h)
  · rw [←map_natCast (A).subtype]
    exact ((A).valuation_lt_one_iff _).mp ((IsLocalRing.residue_eq_zero_iff _).mp he)

theorem formal_ball_closed (r : L) (hr : w r ≤ 1) :
    IsClosed {x : A | w x ≤ w r} := by
  have e (x y : L) : w x ≤ w y ↔ localValuation v x ≤ localValuation v y :=
    (localValuation v).isEquiv_valuation_valuationSubring.symm x y
  by_cases hz : r = 0
  · simp only [hz,map_zero,nonpos_iff_eq_zero,Valuation.zero_iff]
    exact isClosed_eq (continuous_subtype_val) continuous_const
  let z : A := ⟨r,((A).valuation_le_one_iff _).mp hr⟩
  have hn : z ≠ 0 := fun h => hz (congrArg (A).subtype h)
  have hs : {x : A | w x ≤ w r} = localResidueIdeal v (localNatOrder v z) := by
    ext x
    change w x ≤ w r ↔ x ∈ localResidueIdeal v (localNatOrder v z)
    rw [mem_localResidueIdeal,←localNatOrder_val v z hn]
    exact e _ _
  rw [hs]
  exact localResidueIdeal_closed v _

theorem formal_ball_translate (r : L) (hr : w r ≤ 1) (x : A) :
    IsClosed {y : A | w ((y:L)-x) ≤ w r} :=
  (formal_ball_closed v r hr).preimage (continuous_id.sub continuous_const)

theorem formal_power_zero (r x : L) (hr : w r < 1) (h : ∀ n : ℕ, w x ≤ w r ^ n) : x = 0 := by
  have hv : localValuation v r < 1 :=
    (Valuation.isEquiv_iff_val_lt_one.mp (localValuation v).isEquiv_valuation_valuationSubring).mpr hr
  by_contra hn
  have hx := (localValuation v).ne_zero_iff.mpr hn
  have he (n : ℕ) : localValuation v x ≤ localValuation v r ^ n := by
    rw [←map_pow]
    apply ((localValuation v).isEquiv_valuation_valuationSubring.symm _ _).mp
    rw [map_pow]
    exact h n
  have hs : localValuation v r ≠ 0 := by
    intro h₀
    exact hx (le_antisymm (by simpa [h₀] using he 1) zero_le)
  have hv' := hv
  rw [←WithZero.exp_log hs,←WithZero.exp_zero,WithZero.exp_lt_exp] at hv'
  let n := (|(localValuation v x).log|).toNat+1
  have hf := he n
  rw [←WithZero.exp_log hx,←WithZero.exp_log hs,←WithZero.exp_nsmul,WithZero.exp_le_exp,nsmul_eq_mul] at hf
  dsimp [n] at hf
  have hb := mul_le_mul_of_nonneg_left (show (localValuation v r).log ≤ -1 by omega)
    (show 0 ≤ (↑((|(localValuation v x).log|).toNat+1):ℤ) by omega)
  rw [Nat.cast_add,Nat.cast_one] at hb
  rw [Int.toNat_of_nonneg (abs_nonneg _)] at hb hf
  have he' := neg_le_abs ((localValuation v x).log)
  omega

end SelmerRank.HigherRecord
