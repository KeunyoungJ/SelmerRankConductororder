import SelmerRank.HigherProjectedExact
import SelmerRank.HigherPointwiseError

/-! A finite family of projected archimedean windows has a common
Haar main term with the joint auxiliary labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherWeilLattice HomogeneousDiscriminant CubicWeilFinite
variable {K : Type} [Field K] [NumberField K] {n e : ℕ} {J : Type} [Fintype J]
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K)) (c : ℕ)
    (t : Data (n+1) K)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (A : J → Labels K (n+1) c → Set (Index (n+1) K → ℝ))
    (B : J → Set (Index (n+1) K → ℝ))

def windowMain (j : J) :=
  volume.real (B j) / ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1) *
    ∫ x, labelWeight S w (fun y T => volumeRatio c (A j) (B j) (labels D c y (S ∪ T)))
      x (D.activePrimes S x) ∂vectorLaw K (n+1)

include t in
theorem window_main_eq (hn : 0 < n) (he : 0 < e) (hc : 0 < c)
    (hw : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (hp : ∀ (T : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1)) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (D.selectedIdeal S x T) → D.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x T) c v) →
      w v (x v) = w v (y v))
    (hA : ∀ j l, A j l ⊆ B j) (hB : ∀ j, volume (B j) ≠ ⊤) (a : J → ℝ) :
    (∑ j, a j * windowMain D S c w A B j) =
    (∫ x, localProduct S w x (D.activePrimes S x) *
      (∑ j, a j * volume.real (A j (labels D c x (S ∪ D.activePrimes S x)))) ∂vectorLaw K (n+1)) /
        ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1) := by
  let f := fun j x => labelWeight S w (fun y T =>
    volumeRatio c (A j) (B j) (labels D c y (S ∪ T))) x (D.activePrimes S x)
  let g := fun j x => (a j * volume.real (B j)) * f j x
  have hi (j) : Integrable (g j) (vectorLaw K (n+1)) :=
    (active_integrable D S c t hn he hc w hw hp (volumeRatio c (A j) (B j)) (fun l =>
      ⟨(ratio_range c _ _ (hB j) (hA j) l).1,(ratio_range c _ _ (hB j) (hA j) l).2.1⟩)).const_mul _
  have h : (fun x => localProduct S w x (D.activePrimes S x) *
      (∑ j, a j * volume.real (A j (labels D c x (S ∪ D.activePrimes S x))))) =
      fun x => ∑ j, g j x := by
    funext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g,f,labelWeight]
    rw [← (ratio_range c _ _ (hB j) (hA j) (labels D c x (S ∪ D.activePrimes S x))).2.2]
    ring
  rw [h,integral_finsetSum _ (fun j _ => hi j),Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold windowMain
  dsimp only [g,f]
  rw [integral_const_mul]
  ring

end SelmerRank.HigherRecord
