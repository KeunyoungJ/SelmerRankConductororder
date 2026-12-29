import SelmerRank.HigherProjectedCount

/-! A joint auxiliary label on the selected finite places is fixed
by the same residue tuple as each signed coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K)) (c : ℕ)

abbrev Labels (K : Type) [Field K] [NumberField K] (d c : ℕ) :=
  Σ J : Finset (FinitePrime K), ∀ v : J, Σ j : ℕ,
    Fin d → LocalIntegers v.val ⧸ localResidueIdeal v.val (c*(1+j))

def labels (x : AdelicVectors K (n+1)) (J : Finset (FinitePrime K)) : Labels K (n+1) c :=
  ⟨J,fun v => let j := localNatOrder v.val (D.eval (x v.val))
             ⟨j,localVectorResidue v.val (n+1) (c*(1+j)) (x v.val)⟩⟩

theorem labels_eq (I : NonzeroIntegralIdeal K) (hc : 0 < c)
    (x y : AdelicVectors K (n+1)) (hx : RegularVector D x) (hs : selected D S I x)
    (he : labelResidue S I c x = labelResidue S I c y)
    (J : Finset (FinitePrime K)) (hJ : J ⊆ places S I) :
    labels D c x J = labels D c y J := by
  apply congrArg (Sigma.mk J)
  funext v
  let T := idealPrimeSupport I \ S
  have hv : v.val ∈ places S I := hJ v.property
  have hm := ((agrees_iff S I c _ _).mpr he) v.val hv
  have hv' : v.val ∈ places S (D.selectedIdeal S x T) := by rw [show D.selectedIdeal S x T = I from hs.2]; exact hv
  have hm' : localVectorCongruent v.val (x v.val) (y v.val)
      (recordPrecisionOrder S (D.selectedIdeal S x T) c v.val) := by
    rw [show D.selectedIdeal S x T = I from hs.2]
    exact hm
  have hν := (D.selectedRecord_localLabels S T x y c hc v.val hv' (hx.1 v.val) hm').2.1
  have hprec := D.selectedRecord_precision S T x c v.val hv'
  rw [show D.selectedIdeal S x T = I from hs.2] at hprec
  rw [hprec] at hm
  dsimp only
  rw [hν]
  exact congrArg (Sigma.mk _) (funext fun i => Ideal.Quotient.eq.mpr (hm i))

theorem label_term (I : NonzeroIntegralIdeal K) (hc : 0 < c)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (ψ : Labels K (n+1) c → ℝ)
    (x : AdelicVectors K (n+1))
    (z : Cylinders S I c (n+1)) :
    signedTerm D S I c w (fun y J => ψ (labels D c y (S ∪ J))) x z =
      if labelResidue S I c x = z.2 then
        coefficient D S I c w z * ψ (labels D c (lift D S I c z.2) (S ∪ z.1.val))
      else 0 := by
  unfold signedTerm
  split
  · rename_i he
    unfold coefficient
    split
    · rename_i h
      have h' := lift_spec D S I c z.2 h.1
      have hJ : S ∪ z.1.val ⊆ places S I := Finset.union_subset_union (Finset.Subset.refl _) z.1.property
      rw [labels_eq D S c I hc _ _ h'.1 h'.2.1 (h'.2.2.trans he.symm) _ hJ]
    · rw [zero_mul,zero_mul]
  · rfl


theorem upper_label (Y : ℝ) (hY : 0 < Y)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ψ : Labels K (n+1) c → ℝ) (hψ : ∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1)
    (x : AdelicVectors K (n+1)) (hx : RegularVector D x) :
    0 ≤ upper D S Y (labelWeight S w (fun y J => ψ (labels D c y (S ∪ J)))) x :=
  upper_nonneg D S Y hY _ x (label_range S w hw _ (fun _ _ => hψ _) x) hx.1 hx.2

theorem weighted_expansion (hc : 0 < c)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ (T : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1)) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (D.selectedIdeal S x T) → D.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x T) c v) →
      w v (x v) = w v (y v))
    (ψ : Labels K (n+1) c → ℝ)
    (x : AdelicVectors K (n+1)) (hx : RegularVector D x) (Y : ℝ) :
    upper D S Y (labelWeight S w (fun y J => ψ (labels D c y (S ∪ J)))) x =
      (∑ I ∈ (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset,
        ∑ᶠ z : Cylinders S I c (n+1), if labelResidue S I c x = z.2 then
          coefficient D S I c w z * ψ (labels D c (lift D S I c z.2) (S ∪ z.1.val))
        else 0) +
        ∑ I ∈ idealNormInterval (K:=K) Y (Y^2), (3:ℝ)^(idealPrimeSupport I \ S).card *
          ∑ᶠ r : Residues S I c (n+1), if labelResidue S I c x = r then bandIndicator D S I c r else 0 := by
  rw [upper_expansion D S c hc w hw _ x hx Y]
  congr 1
  exact Finset.sum_congr rfl fun I _ => finsum_congr fun z => label_term D S c I hc w ψ x z

end SelmerRank.HigherRecord
