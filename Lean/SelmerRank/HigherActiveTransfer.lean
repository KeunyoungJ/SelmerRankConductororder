import SelmerRank.HigherActiveSigned
import SelmerRank.HigherWindowTransfer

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
    (a : J → ℝ)
    (A : J → Labels K (n+1) c → Set (Index (n+1) K → ℝ))
    (B : J → Set (Index (n+1) K → ℝ))


theorem active_window_eq (ha : ∀ j, 0 ≤ a j)
    (z : GlobalTwistedVectors (twist t)) (m : ℝ) (u : ℝ≥0∞)
    (hm : 0 ≤ m)
    (hu : u = ∑ j, if embedding z.val ∈ B j then ENNReal.ofReal (a j) else 0)
    (hA : ∀ j l, A j l ⊆ B j)
    (hψ : ∀ j, embedding z.val ∈ B j →
      embedding z.val ∈ A j (labels D c (globalRecord t z) (S ∪ D.activePrimes S (globalRecord t z))))
    (hprod : localProduct S w (globalRecord t z) (D.activePrimes S (globalRecord t z)) = m) :
    ENNReal.ofReal m * u = ENNReal.ofReal (weightedActive D S c t w a A z) := by
  rw [hu,Finset.mul_sum,weightedActive,ENNReal.ofReal_sum_of_nonneg (fun j _ =>
    mul_nonneg (ha j) (by dsimp only [activeWeight]; rw [hprod]; split <;> simp [hm]))]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [activeWeight]
  rw [hprod]
  split
  · rename_i hj
    rw [ite_eq_left (hψ j hj),mul_one,mul_comm,ENNReal.ofReal_mul (ha j)]
  · rename_i hj
    rw [ite_eq_right (fun h => hj (hA j _ h)),mul_zero,mul_zero,mul_zero,ENNReal.ofReal_zero]

theorem orbit_sum_exact {Y : Type} (T : Finset Y)
    (φ : I → Y) (hφ : Function.Injective φ)
    (f : I → ℝ≥0∞) (u : Y → ℝ≥0∞)
    (hT : ∀ i, f i ≠ 0 → φ i ∈ T)
    (hf : ∀ i, f i = u (φ i)) :
    (∑' i, f i) = ∑ y ∈ T, if y ∈ Set.range φ then u y else 0 := by
  let R := T.finite_toSet.preimage hφ.injOn
  rw [tsum_eq_sum (s:=R.toFinset) (fun i hi => by
    by_contra hn
    exact hi (R.mem_toFinset.mpr (hT i hn)))]
  have he : R.toFinset.image φ = T.filter (fun y => y ∈ Set.range φ) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter,Set.mem_range,Set.Finite.mem_toFinset,
      Set.mem_preimage,Finset.mem_coe]
    exact ⟨by rintro ⟨i,hi,rfl⟩; exact ⟨hi,i,rfl⟩,by rintro ⟨hy,i,rfl⟩; exact ⟨i,hy,rfl⟩⟩
  rw [←Finset.sum_filter,←he,Finset.sum_image hφ.injOn]
  exact Finset.sum_congr rfl fun i _ => hf i

def missedWeight {R : Type} [Group R] [MulAction R (Fin (n+1) → K)]
    (x : I → Fin (n+1) → K) (T : Finset (GlobalTwistedVectors (twist t))) :=
  ∑ z ∈ T, if ∃ i, z.val ∈ MulAction.orbit R (x i) then 0 else weightedActive D S c t w a A z

theorem weighted_transfer_exact
    {G : InfinitePlace K → Type} [∀ v, Group (G v)] [MulAction (Arch G) (Vectors K (n+1))]
    {R : Type} [Group R] [MulAction R (Fin (n+1) → K)]
    (W₀ : Set (Arch G)) (g : Arch G)
    (P₀ : (Fin (n+1) → K) → Prop)
    (hP : ∀ y, P₀ y ↔ ∀ v, localVectorIntegral v (twist t v (algebraMap K (LocalField v) ∘ y)))
    (T : Finset (GlobalTwistedVectors (twist t)))
    (hs : ∀ z : GlobalTwistedVectors (twist t), ∀ j, embedding z.val ∈ B j → z ∈ T)
    (x : I → Fin (n+1) → K) (r : I → Vectors K (n+1)) (m : I → ℝ)
    (hdis : ∀ i j, x i ∈ MulAction.orbit R (x j) → i = j)
    (ha : ∀ j, 0 ≤ a j) (hw : ∀ v u, 0 ≤ w v u ∧ w v u ≤ 1)
    (hA : ∀ j l, A j l ⊆ B j)
    (hu : ∀ i, ∀ z : GlobalTwistedVectors (twist t), z.val ∈ MulAction.orbit R (x i) →
      weightOf (r i) (embed z.val) g W₀ = ∑ j, if embedding z.val ∈ B j then ENNReal.ofReal (a j) else 0)
    (hψ : ∀ i, ∀ z : GlobalTwistedVectors (twist t), z.val ∈ MulAction.orbit R (x i) →
      ∀ j, embedding z.val ∈ B j →
      embedding z.val ∈ A j (labels D c (globalRecord t z) (S ∪ D.activePrimes S (globalRecord t z))))
    (hprod : ∀ i, ∀ z : GlobalTwistedVectors (twist t), z.val ∈ MulAction.orbit R (x i) →
      localProduct S w (globalRecord t z) (D.activePrimes S (globalRecord t z)) = m i) :
    (∑' i, ENNReal.ofReal (m i) * ∑' y : IntegralOrbitPoint (G:=R) (x i) P₀,
      weightOf (r i) (embed y.val) g W₀) =
      ENNReal.ofReal ((∑ z ∈ T, weightedActive D S c t w a A z) - missedWeight (R:=R) D S c t w a A x T) := by
  let Y := Σ i, IntegralOrbitPoint (G:=R) (x i) P₀
  let φ : Y → GlobalTwistedVectors (twist t) := fun y => ⟨y.2.val,(hP _).mp y.2.property.2⟩
  have hi : Function.Injective φ := fun _ _ e => shell_injective x P₀ hdis (congrArg Subtype.val e)
  have hf (z : GlobalTwistedVectors (twist t)) : z ∈ Set.range φ ↔ ∃ i, z.val ∈ MulAction.orbit R (x i) := by
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.1,y.2.property.1⟩
    · rintro ⟨i,hy⟩
      exact ⟨⟨i,z.val,hy,(hP _).mpr z.property⟩,Subtype.ext rfl⟩
  let f := fun y : Y => ENNReal.ofReal (m y.1) * weightOf (r y.1) (embed y.2.val) g W₀
  have he : (∑' i, ENNReal.ofReal (m i) * ∑' y : IntegralOrbitPoint (G:=R) (x i) P₀,
      weightOf (r i) (embed y.val) g W₀) = ∑' y, f y := by
    rw [ENNReal.tsum_sigma']
    exact tsum_congr fun _ => ENNReal.tsum_mul_left.symm
  rw [he,orbit_sum_exact T φ hi f (fun z => ENNReal.ofReal (weightedActive D S c t w a A z)) ?_ ?_]
  · unfold missedWeight
    rw [←Finset.sum_sub_distrib,ENNReal.ofReal_sum_of_nonneg (fun z _ => ?_)]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [hf]
      split <;> simp
    · split
      · rw [sub_zero]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (by
          dsimp only [activeWeight]
          exact mul_nonneg (product_range S w hw _ _).1 (by split <;> simp))
      · rw [sub_self]
  · intro y hy
    by_contra hn
    apply hy
    have h := hu y.1 (φ y) y.2.property.1
    dsimp only [f]
    rw [show y.2.val = (φ y).val from rfl,h]
    rw [Finset.sum_eq_zero (fun j _ => ite_eq_right (fun hj => hn (hs _ _ hj))),mul_zero]
  · intro y
    have h := hprod y.1 (φ y) y.2.property.1
    exact active_window_eq D S c t w a A B ha _ _ _ (h ▸ (product_range S w hw _ _).1)
      (hu y.1 (φ y) y.2.property.1) hA (hψ y.1 (φ y) y.2.property.1) h

end SelmerRank.HigherRecord
