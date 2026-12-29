import SelmerRank.HigherKramerOddLift
import SelmerRank.HigherHilbertIndex
import SelmerRank.QuarticLowDiscSolubility

/-! A base element in a ramified quadratic extension is a square
times a base unit. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddUnitChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_unit (d : Kˣ) (he : ordPrime K v d = 1)
    (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (x : F) (hx : x ≠ 0) :
    ∃ b : F, w b = 1 ∧ ∃ y : QuadraticField (finiteUnitsMap v d) h,
      algebraMap F _ x = y^2 * algebraMap F _ b := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let i := algebraMap F L
  let r := quadraticRoot a h
  have ha : w a.val = WithZero.exp (-1) := by
    change w (algebraMap K F d.val) = _
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,he]
  let n := (w x).log
  let b := x * (a^n).val
  have hb : w b = 1 := by
    rw [show b = x*(a^n).val from rfl,map_mul,Units.val_zpow_eq_zpow_val,map_zpow₀,ha,
      ←WithZero.exp_log ((w).ne_zero_iff.mpr hx),←WithZero.exp_zsmul,←WithZero.exp_add]
    simp [n]
  have h₁ : i x = (r⁻¹^n)^2 * i b := by
    rw [←zpow_natCast,←zpow_mul,mul_comm n,zpow_mul,
      zpow_natCast,inv_pow,show r^2 = i a.val from quadraticRoot_sq a h,←map_inv₀,
      ←map_zpow₀,←map_mul]
    congr 1
    rw [show b = x*(a^n).val from rfl,Units.val_zpow_eq_zpow_val,inv_zpow,mul_left_comm,
      inv_mul_cancel₀ (zpow_ne_zero _ a.ne_zero),mul_one]
  exact ⟨b,hb,_,h₁⟩

theorem kramer_unit_product_square (hv : (6:𝓞 K) ∉ v.asIdeal)
    (x y : F) (hx : w x = 1) (hy : w y = 1)
    (hn : ∀ z : F, z^2 ≠ x) (hm : ∀ z : F, z^2 ≠ y) : ∃ z : F, z^2 = x*y := by
  let A := LocalIntegers v
  let φ := IsLocalRing.residue A
  let a : A := ⟨x,hx.le⟩
  let b : A := ⟨y,hy.le⟩
  have ha : φ a ≠ 0 := (localResidue_nonzero_iff_valuation_one v a).mpr hx
  have hb : φ b ≠ 0 := (localResidue_nonzero_iff_valuation_one v b).mpr hy
  let : Fintype (LocalResidue v) := Fintype.ofFinite _
  have hs : IsSquare (φ (a*b)) := by
    rw [map_mul]
    rcases hilbert_residue_square_pair _ _ ha hb with h|h|h
    · obtain ⟨z,hz⟩ := local_residue_square_lift v hv a ha h
      exact (hn z hz).elim
    · obtain ⟨z,hz⟩ := local_residue_square_lift v hv b hb h
      exact (hm z hz).elim
    · exact h
  exact local_residue_square_lift v hv (a*b) (by rw [map_mul]; exact mul_ne_zero ha hb) hs


theorem kramer_odd_pair_square (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1)
    (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (x y : F) (hxy : ∀ z : QuadraticField (finiteUnitsMap v d) h, z^2 ≠ algebraMap F _ (x*y)) :
    (∃ z : QuadraticField (finiteUnitsMap v d) h, z^2 = algebraMap F _ x) ∨
      ∃ z : QuadraticField (finiteUnitsMap v d) h, z^2 = algebraMap F _ y := by
  let i := algebraMap F (QuadraticField (finiteUnitsMap v d) h)
  by_contra! hn
  have hu : x*y ≠ 0 := fun e => hxy 0 (by rw [e,map_zero,zero_pow (by decide)])
  obtain ⟨b,hb,s,hs⟩ := kramer_odd_unit v d he h x (left_ne_zero_of_mul hu)
  obtain ⟨c,hc,t,ht⟩ := kramer_odd_unit v d he h y (right_ne_zero_of_mul hu)
  obtain ⟨z,hz⟩ := kramer_unit_product_square v hv b c hb hc
    (fun u hu => hn.1 (s*i u) (by rw [mul_pow,←map_pow,hu,hs]))
    (fun u hu => hn.2 (t*i u) (by rw [mul_pow,←map_pow,hu,ht]))
  apply hxy (s*t*i z)
  rw [mul_pow,mul_pow,←map_pow,hz,map_mul,map_mul,hs,ht]
  ring

end SelmerRank.HigherRecord

