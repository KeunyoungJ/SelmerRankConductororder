import SelmerRank.HigherBetaUpper

/-! One cutoff and one residue precision work for all content classes
and all beta lattices of a fixed test. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}

def WindowPrecision (D : HomogeneousDiscriminant n e)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ) (c : ℕ) :=
  ∀ (S T : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1)) (v : FinitePrime K),
    v ∈ S ∪ idealPrimeSupport (D.selectedIdeal S x T) → D.eval (x v) ≠ 0 →
    localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x T) c v) →
    w v (x v) = w v (y v)

theorem common_precision (D : HomogeneousDiscriminant n e)
    (w : ClassGroup (𝓞 K) → ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (h : ∀ c, ∃ j, 0 < j ∧ WindowPrecision D (w c) j) (m : ℕ) :
    ∃ k, 0 < k ∧ m ≤ k ∧ ∀ c, WindowPrecision D (w c) k := by
  choose j hj hp using h
  let k := max m (Finset.univ.sup j)
  have hk (c) : j c ≤ k := (Finset.le_sup (f:=j) (Finset.mem_univ c)).trans (le_max_right _ _)
  refine ⟨k,(hj 1).trans_le (hk 1),le_max_left _ _,fun c S T x y v hv hx he => ?_⟩
  have hw : recordPrecisionOrder S (D.selectedIdeal S x T) (j c) v ≤
      recordPrecisionOrder S (D.selectedIdeal S x T) k v := by
    rw [D.selectedRecord_precision S T x (j c) v hv,D.selectedRecord_precision S T x k v hv]
    exact Nat.mul_le_mul_right _ (hk c)
  exact hp c S T x y v hv hx fun i => localResidueIdeal_mono v hw (he i)

theorem threshold_with_cost {I : Type} [Fintype I] [Nonempty I] (P : I → ℝ → ℝ → Prop)
    (h : ∀ i, ∃ Z₀ C : ℝ, 2 ≤ Z₀ ∧ 0 ≤ C ∧ ∀ Z, Z₀ ≤ Z → P i Z C) :
    ∃ (Z₀ : ℝ) (C : I → ℝ), 2 ≤ Z₀ ∧ (∀ i, 0 ≤ C i) ∧ ∀ i Z, Z₀ ≤ Z → P i Z (C i) := by
  choose Y C hY hC ht using h
  obtain ⟨Z₀,hZ₀,hP⟩ := common_threshold (fun i Z => P i Z (C i)) (fun i => ⟨Y i,hY i,ht i⟩)
  exact ⟨Z₀,C,hZ₀,hC,hP⟩

end SelmerRank.HigherRecord
