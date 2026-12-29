import SelmerRank.LocalSquareNeighborhood
import SelmerRank.LocalPolynomialSmooth
import SelmerRank.QuarticLocalFieldHaar

/-! The filtration by principal units and the exact change of depth
under squaring in a finite completion. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local notation "T" => residueThreshold
local notation "e" => localNatOrder v (2:LocalIntegers v)

theorem hilbert_two_value : w (2:F) = T e :=
  localNatOrder_val v 2 (localNatCast_ne_zero v (by decide : (2:ℕ) ≠ 0))

theorem hilbert_one_near (n : ℕ) (hn : 0 < n) (x : F) (h : w (x-1) ≤ T n) : w x = 1 := by
  have hw := (w).map_add_eq_of_lt_left (show w (x-1) < w 1 by
    rw [map_one]; exact h.trans_lt (residueThreshold_lt_one hn))
  rw [add_sub_cancel,map_one] at hw
  exact hw

def hilbertLevel (n : ℕ) (hn : 0 < n) : Subgroup Fˣ where
  carrier := {x | w (x.val-1) ≤ T n}
  one_mem' := by change w ((1:Fˣ).val-1) ≤ T n; simp only [Units.val_one,sub_self,map_zero]; exact zero_le
  mul_mem' := by
    intro x y hx hy
    change w (x.val-1) ≤ T n at hx
    change w (y.val-1) ≤ T n at hy
    change w (x.val*y.val-1) ≤ T n
    rw [show x.val*y.val-1 = x.val*(y.val-1)+(x.val-1) by ring]
    apply ((w).map_add _ _).trans
    rw [map_mul,hilbert_one_near v n hn _ hx,one_mul]
    exact max_le hy hx
  inv_mem' := by
    intro x hx
    change w (x.val-1) ≤ T n at hx
    change w ((x⁻¹).val-1) ≤ T n
    rw [Units.val_inv_eq_inv_val]
    rw [show x.val⁻¹-1=-(x.val-1)/x.val by field_simp; ring,map_div₀,(w).map_neg,
      hilbert_one_near v n hn _ hx,div_one]
    exact hx

theorem hilbert_square_depth (n : ℕ) (hn : e < n) (x : F) (hx : w (x-1) ≤ T n) :
    w (x^2-1) = w (x-1) * T e := by
  have h : w (x-1) < w (2:F) := by
    rw [hilbert_two_value]
    exact hx.trans_lt (by rw [residueThreshold,residueThreshold,WithZero.exp_lt_exp]; omega)
  rw [show x^2-1=(x-1)*(2+(x-1)) by ring,map_mul,(w).map_add_eq_of_lt_left h,hilbert_two_value]

theorem hilbert_square_lift (n : ℕ) (hn : e < n) (x : Fˣ) (hx : w (x.val-1) ≤ T (n+e)) :
    ∃ y : Fˣ, w (y.val-1) ≤ T n ∧ y^2 = x := by
  obtain ⟨r,hr⟩ := square_of_close_one v x.val
    (hx.trans (residueThreshold_antitone (by omega)))
  obtain ⟨y,hy,hz⟩ : ∃ y : F, y^2 = x.val ∧ w (y-1) ≤ w (y+1) := by
    rcases le_total (w (r-1)) (w (r+1)) with h|h
    · exact ⟨r,hr,h⟩
    · exact ⟨-r,by rw [neg_sq,hr],by
        rw [show -r-1=-(r+1) by ring,show -r+1=-(r-1) by ring,(w).map_neg,(w).map_neg]
        exact h⟩
  have h₀ : y ≠ 0 := fun h => x.ne_zero (hy.symm.trans (by rw [h]; simp))
  have he : w (2:F) ≤ w (y+1) := by
    rw [show (2:F)=(y+1)-(y-1) by ring]
    exact ((w).map_sub _ _).trans (max_le le_rfl hz)
  rw [←hy,show y^2-1=(y-1)*(y+1) by ring,map_mul,←residueThreshold_mul,←hilbert_two_value] at hx
  have h₂ : 0 < w (2:F) := (w).pos_iff.mpr (by norm_num)
  exact ⟨Units.mk0 y h₀,le_of_mul_le_mul_right ((mul_le_mul' le_rfl he).trans hx) h₂,Units.ext hy⟩

end SelmerRank.HigherRecord

