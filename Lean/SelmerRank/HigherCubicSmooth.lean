import SelmerRank.HigherCubicCone
import SelmerRank.HigherCubicFrobenius

/-! The geometric singular cases in the finite-field smooth point criterion.
Only the existence of a point on a nonsingular plane cubic remains. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k : Type} [Field k]

theorem cubic_singular_split [Fintype k] (a : Fin 10 → k) (h₂ : (2:k) ≠ 0)
    (x : Fin 3 → AlgebraicClosure k) (hx : x ≠ 0)
    (hs : cubicSingular (algebraMap k (AlgebraicClosure k) ∘ a) x)
    (hn : ¬cubicSmoothPoint a) :
    cubicSplitLinear (algebraMap k (AlgebraicClosure k) ∘ a) := by
  let L := AlgebraicClosure k
  let φ := algebraMap k L
  let σ := FiniteField.frobeniusAlgHom k L
  have ht := cubic_singular_frobenius a x hs
  let M : Matrix (Fin 3) (Fin 3) L := Matrix.of fun i j => ![x,σ ∘ x,σ ∘ (σ ∘ x)] j i
  by_cases hd : M.det = 0
  · obtain ⟨z,hz,he⟩ := cubic_secant_fixed a x hx hs ht hd
    have hg : cubicGradient a z = 0 := by
      by_contra e
      exact hn ⟨z,hz,he,Function.ne_iff.mp e⟩
    have hi : φ ∘ z ≠ 0 := fun e => hz (funext fun i =>
      φ.injective ((congrFun e i).trans (map_zero φ).symm))
    apply cubic_cone_split _ (φ ∘ z) hi
    · rw [cubicSingular,cubic_value_map,cubic_gradient_map,he,hg,map_zero]
      exact ⟨rfl,funext fun _ => map_zero φ⟩
    · rw [cubic_hessian_map,cubic_hessian_zero a z h₂ ⟨he,hg⟩ hn,Matrix.map_zero]
      exact map_zero _
    · rw [←map_ofNat φ]
      exact (map_ne_zero_iff _ φ.injective).mpr h₂
  exact cubic_three_singular _ x _ _ hs ht (cubic_singular_frobenius _ _ ht) hd

/-- The smooth case of the finite-field point statement, phrased with
geometric nonsingularity and a rational projective zero. -/
def SmoothCubicPoint (k : Type) [Field k] : Prop :=
  (2:k) ≠ 0 → (3:k) ≠ 0 → ∀ a : Fin 10 → k, a ≠ 0 →
    (∀ x : Fin 3 → AlgebraicClosure k, x ≠ 0 →
      ¬ cubicSingular (algebraMap k (AlgebraicClosure k) ∘ a) x) →
    ∃ x : Fin 3 → k, x ≠ 0 ∧ cubicValue a x = 0

theorem cubic_smooth_criterion [Finite k] (h : SmoothCubicPoint k) :
    FisherSillsCubicSmoothPoint k := by
  let : Fintype k := Fintype.ofFinite k
  intro h₂ h₃ a ha hs
  by_contra hn
  have hreg (x : Fin 3 → AlgebraicClosure k) (hx : x ≠ 0)
      (he : cubicSingular (algebraMap k (AlgebraicClosure k) ∘ a) x) : False :=
    hs (cubic_singular_split a h₂ x hx he hn)
  obtain ⟨z,hz,he⟩ := h h₂ h₃ a ha hreg
  have hg : cubicGradient a z = 0 := by
    by_contra e
    exact hn ⟨z,hz,he,Function.ne_iff.mp e⟩
  let φ := algebraMap k (AlgebraicClosure k)
  apply hreg (φ ∘ z) (fun e => hz (funext fun i =>
    φ.injective ((congrFun e i).trans (map_zero φ).symm)))
  rw [cubicSingular,cubic_value_map,cubic_gradient_map,he,hg,map_zero]
  exact ⟨rfl,funext fun _ => map_zero φ⟩

end SelmerRank.HigherRecord
