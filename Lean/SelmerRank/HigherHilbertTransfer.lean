import SelmerRank.CubicUnitRatio

/-! Transfer of a norm index through a subgroup of finite index.
The comparison uses both the norm and the difference maps. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Subgroup SelmerRank.CubicNormIndex
open scoped Classical
namespace SelmerRank.HigherRecord
variable {A : Type} [CommGroup A]

theorem hilbert_index_transfer (P : Subgroup A) (h : P.index ≠ 0)
    (N d : A →* A) (hN : N.range ≤ d.ker) (hd : d.range = N.ker)
    (hN' : P.map N ≤ P ⊓ d.ker) (hd' : P.map d ≤ P ⊓ N.ker)
    (hr : unitIndex P N d = 2 * unitIndex P d N) :
    N.range.relIndex d.ker = 2 := by
  have a := unit_index_compare P ⊤ le_top N d
    (by rw [Subgroup.map_top,top_inf_eq]; exact hN) hN'
  have b := unit_index_compare P ⊤ le_top d N
    (by rw [Subgroup.map_top,top_inf_eq,hd]) hd'
  have hx := index_factor N P ⊤ le_top
  have hy := index_factor d P ⊤ le_top
  rw [inf_top_eq,relIndex_top_right] at hx hy
  rw [top_inf_eq,top_inf_eq,relIndex_top_right] at a b
  have h1 : unitIndex ⊤ d N = 1 := by
    rw [unitIndex,top_inf_eq,Subgroup.map_top,hd,relIndex_self]
  rw [h1,one_mul] at b
  have he : unitIndex ⊤ N d * P.index = 2 * P.index := by
    rw [← a,hr,← b]
    ac_rfl
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h)
  rw [←he,unitIndex,top_inf_eq,Subgroup.map_top]

end SelmerRank.HigherRecord

