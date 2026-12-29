import SelmerRank.RepresentationSignedTail

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Classical NumberField ENNReal BigOperators

namespace SelmerRank.HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
variable (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K))

def signedRecordWeight (w : AdelicVectors K (n+1) → FinitePrime K → ℝ)
    (Ψ : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (x : AdelicVectors K (n+1)) (J : Finset (FinitePrime K)) : ℝ :=
  (∏ v ∈ S,w x v)*(∏ v ∈ J,w x v)*Ψ x (S∪J)

theorem signedRecordWeight_abs (w : AdelicVectors K (n+1) → FinitePrime K → ℝ)
    (Ψ : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (hw : ∀ x v, |w x v|≤1) (hΨ : ∀ x J, |Ψ x J|≤1) :
    ∀ x J, |signedRecordWeight S w Ψ x J|≤1 := by
  intro x J
  have hprod (T : Finset (FinitePrime K)) : |∏ v ∈ T,w x v|≤1 := by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _=>abs_nonneg _) (fun v _=>hw x v)).trans_eq (by simp)
  rw [signedRecordWeight,abs_mul,abs_mul]
  exact (mul_le_mul (mul_le_mul (hprod S) (hprod J) (abs_nonneg _) (by norm_num))
    (hΨ x (S∪J)) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem signedRecordWeight_full (w : AdelicVectors K (n+1) → FinitePrime K → ℝ)
    (Ψ : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (x : AdelicVectors K (n+1)) :
    signedRecordWeight S w Ψ x (D.activePrimes S x) =
      (∏ v ∈ S ∪ D.activePrimes S x,w x v)*Ψ x (S∪D.activePrimes S x) := by
  unfold signedRecordWeight
  rw [Finset.prod_union]
  unfold activePrimes
  split
  · exact Finset.disjoint_sdiff
  · simp

/-- The signed subset expansion of the bounded record-dependent
weight in H, ar192(iii), on the standard product probability lattice. -/
theorem actualRecordWeight_tail (hn : 0<n) (he : 0<e) (Y : ℝ) (hY : 0<Y)
    (w : AdelicVectors K (n+1) → FinitePrime K → ℝ)
    (Ψ : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (hw : ∀ x v, |w x v|≤1) (hΨ : ∀ x J, |Ψ x J|≤1) :
    (∫⁻ x, ENNReal.ofReal |(∏ v ∈ S ∪ D.activePrimes S x,w x v)*Ψ x (S∪D.activePrimes S x) -
      D.truncatedWeight S Y (signedRecordWeight S w Ψ) x| ∂vectorLaw K (n+1)) ≤
      ENNReal.ofReal ((∑' I,D.weightedRecordMass S I)/Y^(1/(4*e):ℝ)) := by
  simp_rw [←D.signedRecordWeight_full S w Ψ]
  exact D.signedIntegral_tail S hn he Y hY _ (signedRecordWeight_abs S w Ψ hw hΨ)

end SelmerRank.HomogeneousDiscriminant
