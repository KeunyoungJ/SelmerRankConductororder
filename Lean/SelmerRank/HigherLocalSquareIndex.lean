import SelmerRank.HigherSquareIndex
import SelmerRank.HigherHilbertTraceOrder
import SelmerRank.HigherHilbertParameter
import SelmerRank.LocalSquareClasses

/-! The square index in a finite completion, including dyadic primes. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField IsDedekindDomain Subgroup
open scoped NumberField Classical nonZeroDivisors
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local notation "e" => localNatOrder v (2:LocalIntegers v)
local notation "J" => MonoidHom.ker (localOrder v)

theorem local_order_zero (x : Fˣ) : x ∈ J ↔ w x.val = 1 := by
  rw [MonoidHom.mem_ker]
  change Multiplicative.ofAdd (-(w x.val).log) = Multiplicative.ofAdd 0 ↔ _
  rw [Equiv.apply_eq_iff_eq,neg_eq_zero]
  constructor
  · intro h
    rw [←WithZero.exp_log ((w).ne_zero_iff.mpr x.ne_zero),h,WithZero.exp_zero]
  · intro h
    rw [h,WithZero.log_one]

theorem local_level_finite (n : ℕ) (hn : 0 < n) :
    (hilbertLevel v n hn).relIndex J ≠ 0 := by
  let H := hilbertLevel v n hn
  let Q := J ⧸ H.subgroupOf J
  let x : Q → J := Quotient.out
  have hx (a : Q) : w (x a).val.val = 1 := (local_order_zero v _).mp (x a).property
  let f : Q → A ⧸ localResidueIdeal v n :=
    fun a => Ideal.Quotient.mk _ ⟨(x a).val.val,(hx a).le⟩
  have hf : Function.Injective f := by
    intro a b he
    have h : w ((x a).val.val-(x b).val.val) ≤ residueThreshold n := by
      apply Ideal.Quotient.eq.mp he
    rw [←Quotient.out_eq a,←Quotient.out_eq b,QuotientGroup.eq_iff_div_mem]
    change w (((x a).val / (x b).val).val-1) ≤ residueThreshold n
    rw [Units.val_div_eq_div_val,div_sub_one (x b).val.ne_zero,map_div₀,hx b,div_one]
    exact h
  let : Finite (A ⧸ localResidueIdeal v n) := localResidueQuotient_finite v n
  let : Finite Q := Finite.of_injective f hf
  exact index_ne_zero_of_finite

theorem local_level_square (n : ℕ) (hn : e < n) :
    (hilbertLevel v n (by omega)).map (powMonoidHom 2) = hilbertLevel v (n+e) (by omega) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have h : w (y.val^2-1) ≤ residueThreshold (n+e) := by
      rw [hilbert_square_depth v n hn _ hy,←residueThreshold_mul]
      exact mul_le_mul_of_nonneg_right (show w (y.val-1) ≤ residueThreshold n from hy) zero_le
    rw [powMonoidHom_apply]
    exact (show w ((y^2).val-1) ≤ residueThreshold (n+e) by rw [Units.val_pow_eq_pow_val]; exact h)
  · intro hx
    obtain ⟨y,hy,h⟩ := hilbert_square_lift v n hn _ hx
    exact ⟨y,hy,h⟩


theorem local_level_torsion (n : ℕ) (hn : e < n) :
    (powMonoidHom 2 : Fˣ →* Fˣ).ker ⊓ hilbertLevel v n (by omega) = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hx,hx'⟩
  have he := hilbert_square_depth v n hn x.val hx'
  rw [←Units.val_pow_eq_pow_val,show x ^ 2 = 1 from hx,Units.val_one,sub_self,map_zero] at he
  have h : w (x.val-1) = 0 :=
    (mul_eq_zero.mp he.symm).resolve_right WithZero.exp_ne_zero
  exact Units.ext (sub_eq_zero.mp (by_contra fun hn' => ((w).ne_zero_iff.mpr hn') h))

theorem local_unit_square_index :
    (Subgroup.map (powMonoidHom 2) J).relIndex J = 2 * v.asIdeal.absNorm^e := by
  let n := e+1
  have hn : e < n := Nat.lt_succ_self _
  have h : hilbertLevel v n (by omega) ≤ J :=
    fun x hx => (local_order_zero v x).mpr (hilbert_one_near v n (by omega) _ hx)
  have hJ : (powMonoidHom 2 : Fˣ →* Fˣ).ker ≤ J := by
    intro x hx
    exact (pow_eq_one_iff_left (by decide : 2 ≠ 0)).mp (by rw [←map_pow,show x^2=1 from hx,map_one])
  rw [square_index_torsion _ _ h (local_level_finite v n (by omega)) (local_level_torsion v n hn) hJ,
    local_level_square v n hn,hilbert_level_index,localResidueQuotient_card]

theorem local_square_card :
    Nat.card (SquareClasses F) = 4 * v.asIdeal.absNorm^e := by
  rw [←index_eq_card,squares]
  rw [←relIndex_top_right,←Subgroup.map_top,square_index_step (localOrder v),inf_top_eq,
    local_unit_square_index,←mul_assoc]
  · rfl
  refine ⟨finiteUnitsMap v (globalUniformizer v),trivial,?_⟩
  intro he
  have h := (local_order_zero v _).mp he
  have hu := hilbert_uniformizer_value v 1
  rw [zpow_one,h,←WithZero.exp_zero,WithZero.exp_injective.eq_iff] at hu
  norm_num at hu

end SelmerRank.HigherRecord
