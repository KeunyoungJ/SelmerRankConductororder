import SelmerRank.HigherHilbertTransfer
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Adjoining a cyclic uniformizer subgroup multiplies the norm
index by two and leaves the difference index unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Subgroup SelmerRank.CubicNormIndex
open scoped Classical
namespace SelmerRank.HigherRecord
variable {A : Type} [CommGroup A] (P : Subgroup A) (N D : A →* A) (π : A)

theorem hilbert_power_disjoint (h : ∀ n : ℤ, π^n ∈ P → n = 0) :
    P ⊓ zpowers π = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hx,hy⟩
  obtain ⟨n,rfl⟩ := mem_zpowers_iff.mp hy
  rw [h n hx,zpow_zero]
  exact one_mem _

theorem hilbert_power_index (M B : Subgroup A) (hM : M ≤ B)
    (h : B ⊓ zpowers π = ⊥) (hπ : orderOf π = 0) :
    (M ⊔ zpowers (π^2)).relIndex (B ⊔ zpowers π) = 2 * M.relIndex B := by
  let R := zpowers π
  let S := zpowers (π^2)
  have hS : S ≤ R := by
    rw [show S = zpowers (π^2) from rfl,zpowers_le]
    exact (R).pow_mem (mem_zpowers π) 2
  have h₁ : (M ⊔ S) ⊓ B = M := by
    have h₀ : B ⊓ S = ⊥ := bot_unique ((inf_le_inf_left _ hS).trans h.le)
    rw [sup_inf_assoc_of_le _ hM,inf_comm S,h₀,sup_bot_eq]
  have h₂ : (B ⊔ S) ⊓ R = S := by
    rw [sup_comm,sup_inf_assoc_of_le _ hS,show B ⊓ R = ⊥ from h,sup_bot_eq]
  have h₃ : (M ⊔ S).relIndex (B ⊔ S) = M.relIndex B := by
    have h₀ := relIndex_inf_mul_relIndex (M ⊔ S) B B
    rw [inf_idem,relIndex_self,mul_one,h₁] at h₀
    rw [show B ⊔ S = (M ⊔ S) ⊔ B by rw [sup_right_comm,sup_eq_right.mpr hM],
      relIndex_sup_left,h₀]
  have h₄ : (B ⊔ S).relIndex (B ⊔ R) = 2 := by
    have h₀ := relIndex_inf_mul_relIndex (B ⊔ S) R R
    rw [inf_idem,relIndex_self,mul_one,h₂] at h₀
    rw [show B ⊔ R = (B ⊔ S) ⊔ R by rw [sup_assoc,sup_eq_right.mpr hS],
      relIndex_sup_left,h₀]
    rw [show S = zpowers (π^(2:ℤ)) by simp [S],relIndex_zpowers_zpow,hπ]
    decide
  rw [←relIndex_mul_relIndex _ (B ⊔ S) _ (sup_le_sup_right hM _) (sup_le_sup_left hS _),
    h₃,h₄,mul_comm]

theorem hilbert_power_transfer (h : ∀ n : ℤ, π^n ∈ P → n = 0)
    (hπ : orderOf π = 0) (hD : D π = 1) (hN : N π = π^2)
    (hP : P.map N ≤ P ⊓ D.ker) (hQ : P.map D ≤ P ⊓ N.ker)
    (hU : (P ⊔ zpowers π).index ≠ 0)
    (h₁ : N.range ≤ D.ker) (h₂ : D.range = N.ker)
    (he : unitIndex P N D = unitIndex P D N) :
    N.range.relIndex D.ker = 2 := by
  let U := P ⊔ zpowers π
  have hDU : U.map D = P.map D := by
    rw [show U = P ⊔ zpowers π from rfl,Subgroup.map_sup,MonoidHom.map_zpowers,hD,zpowers_one_eq_bot,sup_bot_eq]
  have hNU : U.map N = P.map N ⊔ zpowers (π^2) := by
    rw [show U = P ⊔ zpowers π from rfl,Subgroup.map_sup,MonoidHom.map_zpowers,hN]
  have hF : U ⊓ D.ker = (P ⊓ D.ker) ⊔ zpowers π := by
    have hK : zpowers π ≤ D.ker := zpowers_le.mpr hD
    unfold U
    rw [sup_comm,sup_inf_assoc_of_le _ hK,sup_comm]
  have hA : U ⊓ N.ker = P ⊓ N.ker := by
    refine le_antisymm ?_ (inf_le_inf_right _ le_sup_left)
    rintro x ⟨hx,hx'⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp hx
    obtain ⟨m,rfl⟩ := mem_zpowers_iff.mp hz
    have h₀ : (π^2)^m ∈ P := by
      have hn : N y ∈ P := (hP ⟨y,hy,rfl⟩).1
      have hxN : N (y * π^m) = 1 := hx'
      rw [map_mul,map_zpow,hN] at hxN
      rw [eq_inv_of_mul_eq_one_right hxN]
      exact inv_mem hn
    rw [←zpow_natCast,←zpow_mul] at h₀
    have h' := h _ h₀
    have hm : m = 0 := by norm_num at h'; omega
    rw [hm,zpow_zero,mul_one] at hx' ⊢
    exact ⟨hy,hx'⟩
  have hB : U.map N ≤ U ⊓ D.ker := by
    rw [hNU,hF]
    exact sup_le_sup hP (zpowers_le.mpr ⟨2,by norm_num⟩)
  have hC : U.map D ≤ U ⊓ N.ker := by rw [hDU,hA]; exact hQ
  have hE : unitIndex U N D = 2 * unitIndex U D N := by
    rw [unitIndex,unitIndex,hNU,hF,hDU,hA]
    unfold unitIndex at he
    rw [←he]
    exact hilbert_power_index π _ _ hP (bot_unique
      ((inf_le_inf_right _ (show P ⊓ D.ker ≤ P from inf_le_left)).trans
        (hilbert_power_disjoint P π h).le)) hπ
  exact hilbert_index_transfer U hU N D h₁ h₂ hB hC hE
end SelmerRank.HigherRecord

