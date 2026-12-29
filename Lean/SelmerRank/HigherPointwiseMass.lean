import SelmerRank.HigherRetainedPositive
import SelmerRank.HigherPointwiseShell

/-! Pointwise passage from the retained orbits to a finite beta
lattice sum. No measurability of the upper bound is required here. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField MulAction
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {I : Type}
    {G : InfinitePlace K → Type} [∀ v, Group (G v)] [MulAction (Arch G) (Vectors K d)]
    {R : Type} [Group R] [MulAction R (Fin d → K)]
attribute [local instance] QuarticPGLChart.completionNormed

theorem pointwise_mass (L : ∀ v, G v → Matrix (Fin d) (Fin d) v.Completion)
    (hact : ∀ g f, g • f = action L g f)
    (W : Set (Arch G)) (H t : ℝ) (g : Arch G)
    (P : (Fin d → K) → Prop) (T : Finset (Fin d → K))
    (hs : ∀ y, P y → Translate L W H t g y → y ∈ T)
    (x : I → Fin d → K) (r : I → Vectors K d) (w : I → ℝ≥0∞)
    (hr : ∀ i v j, ‖r i v j‖ ≤ H * height K t)
    (hdis : ∀ i j, x i ∈ MulAction.orbit R (x j) → i = j)
    (Φ : (Fin d → K) → ℝ≥0∞)
    (hΦ : ∀ i y, y ∈ MulAction.orbit R (x i) → P y →
      w i * weightOf (r i) (embed y) g W ≤ Φ y) :
    (∑' i, w i * ∑' y : IntegralOrbitPoint (G:=R) (x i) P,
      weightOf (r i) (embed y.val) g W) ≤ ∑ y ∈ T, Φ y := by
  let b := fun y : Fin d → K => if y ∈ T then Φ y else 0
  have he : ∑' y, b y = ∑ y ∈ T, Φ y := by
    rw [tsum_eq_sum (s:=T) (fun y hy => ite_eq_right hy)]
    exact Finset.sum_congr rfl fun y hy => ite_eq_left hy
  let a := fun z : Σ i, IntegralOrbitPoint (G:=R) (x i) P =>
    w z.1 * weightOf (r z.1) (embed z.2.val) g W
  have ha : (∑' i, w i * ∑' y : IntegralOrbitPoint (G:=R) (x i) P,
      weightOf (r i) (embed y.val) g W) = ∑' z, a z := by
    rw [ENNReal.tsum_sigma']
    exact tsum_congr fun i => ENNReal.tsum_mul_left.symm
  rw [ha,←he]
  refine ENNReal.summable.tsum_le_tsum_of_inj _ (shell_injective x P hdis)
    (fun _ _ => zero_le) (fun z => ?_) ENNReal.summable
  obtain ⟨i,y⟩ := z
  change w i * weightOf (r i) (embed y.val) g W ≤ b y.val
  by_cases h : weightOf (r i) (embed y.val) g W = 0
  · rw [h,mul_zero]
    exact zero_le
  obtain ⟨a,ha,he⟩ := weightOf_support _ _ _ _ h
  have ht : Translate L W H t g y.val := ⟨a,ha,r i,hr i,by rw [he,hact,hact]⟩
  rw [show b y.val = _ from ite_eq_left (hs _ y.property.2 ht)]
  exact hΦ i _ y.property.1 y.property.2

end SelmerRank.HigherSiegel
