import SelmerRank.LocalMatrixGL
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Choosing a primitive affine chart and completing it to an
integral basis at any finite place. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) {n : ℕ}

theorem primitive_vector (x : Fin (n+1) → LocalField v) (hx : x ≠ 0) :
    ∃ (t : Fin (n+1) → LocalIntegers v) (i : Fin (n+1)) (b : LocalField v), b ≠ 0 ∧
      t i = 1 ∧ ∀ j, (t j:LocalField v) = b * x j := by
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j => localValuation v (x j))
  have hn : x i ≠ 0 := by
    intro he
    apply hx
    funext j
    have h := hi j
    rw [he,map_zero] at h
    by_contra hne
    exact ((map_ne_zero (localValuation v)).mpr hne) (le_bot_iff.mp h)
  let t : Fin (n+1) → LocalIntegers v := fun j => ⟨(x i)⁻¹*x j,by
    change localValuation v ((x i)⁻¹*x j) ≤ 1
    rw [map_mul,map_inv₀,inv_mul_le_iff₀ ((localValuation v).pos_iff.mpr hn),mul_one]
    exact hi j⟩
  refine ⟨t,i,(x i)⁻¹,inv_ne_zero hn,Subtype.ext ?_,fun _ => rfl⟩
  exact inv_mul_cancel₀ hn

theorem integral_column (x : Fin (n+1) → LocalIntegers v) (i : Fin (n+1)) (hi : x i = 1) :
    ∃ h : Matrix (Fin (n+1)) (Fin (n+1)) (LocalIntegers v), IsUnit h.det ∧ ∀ j, h j 0 = x j := by
  let W := (1 : Matrix (Fin (n+1)) (Fin (n+1)) (LocalIntegers v)).updateCol i x
  let σ := Equiv.swap 0 i
  refine ⟨W * σ.permMatrix (LocalIntegers v),?_,fun j => ?_⟩
  · have hw : W.det = 1 := by
      rw [show W = _ from rfl,←cramer_apply,cramer_one]
      exact hi
    rw [det_mul,hw,one_mul,det_permutation]
    exact σ.sign.isUnit.map (Int.castRingHom _)
  · rw [Matrix.mul_apply,Finset.sum_eq_single i]
    · simp [W,σ,Equiv.Perm.permMatrix]
    · intro k _ hk
      have h : σ k ≠ 0 := fun e => hk (σ.injective (e.trans (Equiv.swap_apply_right 0 i).symm))
      simp [Equiv.Perm.permMatrix,h]
    · simp

end SelmerRank.HigherRecord
