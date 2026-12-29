import SelmerRank.HigherActualLabels
import SelmerRank.HigherPointwiseRecord

/-! Remove the real-to-extended truncation at the tested lattice
points, and split the archimedean test from its joint finite label. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField MulAction
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant HigherSiegel
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K)) (c : ℕ)

def archTest (f : Labels K (n+1) c → (Fin (n+1) → K) → ℝ)
    (y : Fin (n+1) → K) (x : AdelicVectors K (n+1)) (T : Finset (FinitePrime K)) :=
  f (labels D c x (S ∪ T)) y

theorem arch_expansion (hc : 0 < c) (Y : ℝ) (hY : 0 < Y)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (hp : ∀ (T : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1)) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (D.selectedIdeal S x T) → D.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x T) c v) →
      w v (x v) = w v (y v))
    (ψ : Labels K (n+1) c → ℝ) (hψ : ∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1)
    (x : AdelicVectors K (n+1)) (hx : RegularVector D x)
    (u : ℝ≥0∞) :
    (ENNReal.ofReal (upper D S Y (labelWeight S w
      (fun y J => ψ (labels D c y (S ∪ J)))) x) * u).toReal =
      (∑ I ∈ (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset,
        ∑ᶠ z : Cylinders S I c (n+1), if labelResidue S I c x = z.2 then
          coefficient D S I c w z * (ψ (labels D c (lift D S I c z.2) (S ∪ z.1.val)) * u.toReal)
        else 0) +
        ∑ I ∈ idealNormInterval (K:=K) Y (Y^2), (3:ℝ)^(idealPrimeSupport I \ S).card *
          ∑ᶠ r : Residues S I c (n+1), if labelResidue S I c x = r then bandIndicator D S I c r * u.toReal else 0 := by
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (upper_label D S c Y hY w hw ψ hψ x hx),
    weighted_expansion D S c hc w hp ψ x hx Y,add_mul,Finset.sum_mul,Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro I _
    let _ := finite S I c (n+1)
    let : Fintype (Cylinders S I c (n+1)) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by split <;> simp [mul_assoc]
  · apply Finset.sum_congr rfl
    intro I _
    let _ := twistedResidueTuple_finite (places S I) (orders S I c) (n+1)
    let : Fintype (Residues S I c (n+1)) := Fintype.ofFinite _
    rw [mul_assoc,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by split <;> simp

end SelmerRank.HigherRecord
