import SelmerRank.HigherWindowBound
import SelmerRank.HigherPointwiseRecord

/-! Insert the nonnegative upper weight into the orbit sum before
discarding the distinctness and exact order conditions. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice HomogeneousDiscriminant CubicWeilFinite
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K] {n e : ℕ} {J I : Type} [Fintype J]
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K)) (c : ℕ)
    (t : Data (n+1) K)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (a : J → ℝ) (Y : ℝ)
    (A : J → Labels K (n+1) c → Set (Index (n+1) K → ℝ))
    (B : J → Set (Index (n+1) K → ℝ))

theorem window_domination (ha : ∀ j, 0 ≤ a j)
    (z : GlobalTwistedVectors (twist t)) (m : ℝ) (u : ℝ≥0∞)
    (hu : u ≤ ∑ j, if embedding z.val ∈ B j then ENNReal.ofReal (a j) else 0)
    (hψ : ∀ j, embedding z.val ∈ B j →
      embedding z.val ∈ A j (labels D c (globalRecord t z) (S ∪ D.activePrimes S (globalRecord t z))))
    (hupper : ∀ ψ : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ,
      0 ≤ ψ (globalRecord t z) (D.activePrimes S (globalRecord t z)) →
      m * ψ (globalRecord t z) (D.activePrimes S (globalRecord t z)) ≤
        upper D S Y (labelWeight S w ψ) (globalRecord t z))
    (hn : ∀ j, 0 ≤ windowWeight D S c t w Y (A j) (B j) z) :
    ENNReal.ofReal m * u ≤ ENNReal.ofReal (weightedWindow D S c t w a Y A B z) := by
  refine (mul_le_mul_of_nonneg_left hu zero_le).trans ?_
  rw [Finset.mul_sum,weightedWindow,ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (ha j) (hn j))]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [windowWeight]
  split
  · rename_i hj
    have h := hupper (fun y T => if embedding z.val ∈ A j (labels D c y (S ∪ T)) then 1 else 0)
      (by simp [hψ j hj])
    simp only [ite_eq_left (hψ j hj),mul_one] at h
    rw [mul_comm,← ENNReal.ofReal_mul (ha j)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (ha j))
  · simp


theorem weighted_transfer
    {G : InfinitePlace K → Type} [∀ v, Group (G v)] [MulAction (Arch G) (Vectors K (n+1))]
    {R : Type} [Group R] [MulAction R (Fin (n+1) → K)]
    (L : ∀ v, G v → Matrix (Fin (n+1)) (Fin (n+1)) v.Completion)
    (hact : ∀ g f, g • f = action L g f)
    (W : Set (Arch G)) (H s : ℝ) (g : Arch G)
    (P : (Fin (n+1) → K) → Prop)
    (hP : ∀ y, P y ↔ ∀ v, localVectorIntegral v (twist t v (algebraMap K (LocalField v) ∘ y)))
    (T : Finset (GlobalTwistedVectors (twist t)))
    (hs : ∀ z : GlobalTwistedVectors (twist t), Translate L W H s g z.val → z ∈ T)
    (x : I → Fin (n+1) → K) (r : I → Vectors K (n+1)) (m : I → ℝ)
    (hr : ∀ i v k, ‖r i v k‖ ≤ H * height K s)
    (hdis : ∀ i j, x i ∈ MulAction.orbit R (x j) → i = j)
    (ha : ∀ j, 0 ≤ a j) (hw : ∀ v u, 0 ≤ w v u ∧ w v u ≤ 1) (hY : 0 < Y)
    (hreg : ∀ z : GlobalTwistedVectors (twist t), ∀ j, embedding z.val ∈ B j →
      RegularVector D (globalRecord t z))
    (hu : ∀ i, ∀ z : GlobalTwistedVectors (twist t), z.val ∈ MulAction.orbit R (x i) →
      weightOf (r i) (embed z.val) g W ≤ ∑ j, if embedding z.val ∈ B j then ENNReal.ofReal (a j) else 0)
    (hψ : ∀ i, ∀ z : GlobalTwistedVectors (twist t), z.val ∈ MulAction.orbit R (x i) →
      ∀ j, embedding z.val ∈ B j →
      embedding z.val ∈ A j (labels D c (globalRecord t z) (S ∪ D.activePrimes S (globalRecord t z))))
    (hupper : ∀ i, ∀ z : GlobalTwistedVectors (twist t), z.val ∈ MulAction.orbit R (x i) →
      ∀ ψ : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ,
      0 ≤ ψ (globalRecord t z) (D.activePrimes S (globalRecord t z)) →
      m i * ψ (globalRecord t z) (D.activePrimes S (globalRecord t z)) ≤
        upper D S Y (labelWeight S w ψ) (globalRecord t z)) :
    (∑' i, ENNReal.ofReal (m i) * ∑' y : IntegralOrbitPoint (G:=R) (x i) P,
      weightOf (r i) (embed y.val) g W) ≤
      ENNReal.ofReal (∑ z ∈ T, weightedWindow D S c t w a Y A B z) := by
  let C := T.image Subtype.val
  let Φ := fun y => if hy : P y then
    ENNReal.ofReal (weightedWindow D S c t w a Y A B ⟨y,(hP y).mp hy⟩) else 0
  have hC : ∀ y, P y → Translate L W H s g y → y ∈ C :=
    fun y hy he => Finset.mem_image.mpr ⟨⟨y,(hP y).mp hy⟩,hs _ he,rfl⟩
  refine (pointwise_mass L hact W H s g P C hC x r (fun i => ENNReal.ofReal (m i)) hr hdis Φ
    (fun i y hy h => ?_)).trans_eq ?_
  · let z : GlobalTwistedVectors (twist t) := ⟨y,(hP y).mp h⟩
    rw [show Φ y = _ from dite_eq_left h]
    exact window_domination D S c t w a Y A B ha z (m i) _ (hu i z hy) (hψ i z hy)
      (hupper i z hy) (fun j => window_nonneg D S c t w hw Y hY _ _ z (hreg z j))
  · rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => weighted_window_nonneg D S c t w hw a ha Y hY A B z (hreg z))]
    unfold C
    rw [Finset.sum_image Subtype.val_injective.injOn]
    exact Finset.sum_congr rfl fun z _ => dite_eq_left ((hP z.val).mpr z.property)

end SelmerRank.HigherRecord
