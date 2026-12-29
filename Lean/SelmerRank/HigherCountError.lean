import SelmerRank.HigherRecordCoefficient
import SelmerRank.HigherBandDiscrepancy
import SelmerRank.HigherBetaResidue

/-! Sum the projected residue discrepancy over the signed
coefficients and the first omitted record band. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField MeasureTheory Filter
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherWeilLattice HomogeneousDiscriminant CubicWeilFinite
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K)) (c : ℕ)

def signedCount (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (Y : ℝ) (a : ∀ I : NonzeroIntegralIdeal K, Cylinders S I c (n+1) → ℝ) :=
  ∑ I ∈ (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset,
    ∑ᶠ z, coefficient D S I c w z * a I z

def bandCount (Y : ℝ) (a : ∀ I : NonzeroIntegralIdeal K, Residues S I c (n+1) → ℝ) :=
  ∑ I ∈ idealNormInterval (K:=K) Y (Y^2), if (D.recordEvent S I).Nonempty then
    (3:ℝ)^(idealPrimeSupport I \ S).card * ∑ᶠ r, bandIndicator D S I c r * a I r else 0

theorem signed_error (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1) (δ k : ℝ)
    (hd : 0 < δ) (hk : 0 < k) (hs : δ*(2*c*(n+1)+3:ℕ) < k/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z B Y : ℝ, 1 ≤ Z → 0 ≤ B → Y ≤ Z^δ →
      ∀ a a' : ∀ I : NonzeroIntegralIdeal K, Cylinders S I c (n+1) → ℝ,
        (∀ I, (I.val.absNorm:ℝ) ≤ Y → ∀ z, |a I z-a' I z| ≤ B*Z^(5/6-k)) →
        |signedCount D S c w Y a - signedCount D S c w Y a'| ≤ C*B*Z^(5/6-k/2) := by
  obtain ⟨C,hC,h⟩ := saving S c (n+1) δ k hd hk hs
  refine ⟨C,hC,fun Z B Y hz hB hy a a' he => ?_⟩
  unfold signedCount
  rw [←Finset.sum_sub_distrib]
  let A := finite_nonzeroIdeal_norm_le (K:=K) Y
  refine le_trans ?_ (h Z B hz hB A.toFinset (fun I hI => (A.mem_toFinset.mp hI).trans hy)
    (fun I z => coefficient D S I c w z * (a I z-a' I z)) (fun I hI z => ?_))
  · apply le_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro I _
    let _ := finite S I c (n+1)
    let : Fintype (Cylinders S I c (n+1)) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,←Finset.sum_sub_distrib]
    simp [mul_sub]
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (coefficient_abs D S I c w hw z)).trans
      (he I (A.mem_toFinset.mp hI) z)


theorem band_error (δ k : ℝ)
    (hd : 0 < δ) (hk : 0 < k) (hs : δ*(2*c*(n+1)+3:ℕ) < k/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z B Y : ℝ, 1 ≤ Z → 0 ≤ B → Y^2 ≤ Z^δ →
      ∀ a a' : ∀ I : NonzeroIntegralIdeal K, Residues S I c (n+1) → ℝ,
        (∀ I, (I.val.absNorm:ℝ) ≤ Y^2 → ∀ r, |a I r-a' I r| ≤ B*Z^(5/6-k)) →
        |bandCount D S c Y a - bandCount D S c Y a'| ≤ C*B*Z^(5/6-k/2+δ) := by
  obtain ⟨C,hC,h⟩ := band_saving D S c (n+1) δ k hd hk hs
  refine ⟨C,hC,fun Z B Y hz hB hy a a' he => ?_⟩
  unfold bandCount
  rw [←Finset.sum_sub_distrib]
  refine le_trans ?_ (h Z B hz hB (idealNormInterval Y (Y^2))
    (fun I hI => ((mem_idealNormInterval _ _ _).mp hI).2.trans hy)
    (fun I r => bandIndicator D S I c r * (a I r-a' I r)) (fun I hI r => ?_))
  · apply le_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro I _
    let _ := twistedResidueTuple_finite (places S I) (orders S I c) (n+1)
    let : Fintype (Residues S I c (n+1)) := Fintype.ofFinite _
    split
    · rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,
        ←mul_sub,←Finset.sum_sub_distrib]
      simp [mul_sub]
    · rw [sub_zero]
  · rw [abs_mul]
    have hh : |bandIndicator D S I c r| ≤ 1 := by unfold bandIndicator; split <;> simp
    exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans
      (he I ((mem_idealNormInterval _ _ _).mp hI).2 r)


theorem count_error (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1) (δ k : ℝ)
    (hd : 0 < δ) (hk : 0 < k) (hs : δ*(2*c*(n+1)+3:ℕ) < k/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z B Y : ℝ, 1 ≤ Z → 0 ≤ B → 1 ≤ Y → Y^2 ≤ Z^δ →
      ∀ a a' : ∀ I : NonzeroIntegralIdeal K, Cylinders S I c (n+1) → ℝ,
      ∀ r r' : ∀ I : NonzeroIntegralIdeal K, Residues S I c (n+1) → ℝ,
        (∀ I, (I.val.absNorm:ℝ) ≤ Y → ∀ z, |a I z-a' I z| ≤ B*Z^(5/6-k)) →
        (∀ I, (I.val.absNorm:ℝ) ≤ Y^2 → ∀ z, |r I z-r' I z| ≤ B*Z^(5/6-k)) →
        |(signedCount D S c w Y a + bandCount D S c Y r) -
         (signedCount D S c w Y a' + bandCount D S c Y r')| ≤ C*B*Z^(5/6-k/2+δ) := by
  obtain ⟨A,hA,ha⟩ := signed_error D S c w hw δ k hd hk hs
  obtain ⟨E,hE,he⟩ := band_error D S c δ k hd hk hs
  refine ⟨A+E,add_nonneg hA hE,fun Z B Y hz hB hY hδ a a' r r' h₁ h₂ => ?_⟩
  rw [add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add (ha Z B Y hz hB (by nlinarith) a a' h₁)
    (he Z B Y hz hB hδ r r' h₂)).trans ?_)
  rw [add_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz (by linarith))
    (mul_nonneg hA hB)) le_rfl

end SelmerRank.HigherRecord
