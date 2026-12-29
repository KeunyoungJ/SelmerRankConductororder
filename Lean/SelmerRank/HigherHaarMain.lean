import SelmerRank.HigherHaarCylinder

/-! The Haar main term in the finite projected count. The band
has a common archimedean region, which normalizes each signed test. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherWeilLattice HomogeneousDiscriminant CubicWeilFinite
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K)) (c : ℕ)
    (t : Data (n+1) K)
local instance mainProbability : IsProbabilityMeasure (vectorLaw K (n+1)) := by
  unfold vectorLaw
  infer_instance

def volumeRatio (A : Labels K (n+1) c → Set (Index (n+1) K → ℝ))
    (B : Set (Index (n+1) K → ℝ)) (l : Labels K (n+1) c) :=
  volume.real (A l) / volume.real B

theorem ratio_range (A : Labels K (n+1) c → Set (Index (n+1) K → ℝ))
    (B : Set (Index (n+1) K → ℝ)) (hB : volume B ≠ ⊤) (hA : ∀ l, A l ⊆ B)
    (l : Labels K (n+1) c) :
    0 ≤ volumeRatio c A B l ∧ volumeRatio c A B l ≤ 1 ∧
      volume.real B * volumeRatio c A B l = volume.real (A l) := by
  have h := measureReal_mono (μ:=volume) (hA l) hB
  unfold volumeRatio
  by_cases h₀ : volume.real B = 0
  · have h₁ : volume.real (A l) = 0 := le_antisymm (h.trans_eq h₀) measureReal_nonneg
    simp [h₀,h₁]
  have hp := lt_of_le_of_ne measureReal_nonneg (Ne.symm h₀)
  exact ⟨div_nonneg measureReal_nonneg hp.le,(div_le_one hp).mpr h,mul_div_cancel₀ _ h₀⟩

def projectedRegion (A : Labels K (n+1) c → Set (Index (n+1) K → ℝ))
    (I : NonzeroIntegralIdeal K) (z : Cylinders S I c (n+1)) :=
  A (labels D c (lift D S I c z.2) (S ∪ z.1.val))

theorem projected_integral (hn : 0 < n) (he : 0 < e) (hc : 0 < c)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ (T : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1)) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (D.selectedIdeal S x T) → D.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x T) c v) →
      w v (x v) = w v (y v))
    (A : Labels K (n+1) c → Set (Index (n+1) K → ℝ))
    (B : Set (Index (n+1) K → ℝ)) (hB : volume B ≠ ⊤) (hA : ∀ l, A l ⊆ B) (Y : ℝ) :
    let ψ := fun y J => volumeRatio c A B (labels D c y (S ∪ J))
    projectedTotal D S c w Y (projectedRegion D S c A) B (projectedMain S c t) =
      volume.real B / ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1) *
        ∫ x, upper D S Y (labelWeight S w ψ) x ∂vectorLaw K (n+1) := by
  intro ψ
  rw [(corrected_integral D S c t hn he hc w hw (volumeRatio c A B) Y).2,
    projectedTotal,mul_add]
  congr 1
  · rw [signedCount,signedCount,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I _
    let _ := finite S I c (n+1)
    let : Fintype (Cylinders S I c (n+1)) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    have h := (ratio_range c A B hB hA (labels D c (lift D S I c z.2) (S ∪ z.1.val))).2.2
    dsimp only [projectedMain,projectedRegion,cylinderMass]
    rw [←h]
    ring
  · rw [bandCount,bandCount,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I _
    split
    · let _ := twistedResidueTuple_finite (places S I) (orders S I c) (n+1)
      let : Fintype (Residues S I c (n+1)) := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [projectedMain,cylinderMass]
      ring
    · rw [mul_zero]


include t in
theorem active_integrable (hn : 0 < n) (he : 0 < e) (hc : 0 < c)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (hp : ∀ (T : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1)) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (D.selectedIdeal S x T) → D.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x T) c v) →
      w v (x v) = w v (y v))
    (ψ : Labels K (n+1) c → ℝ) (hψ : ∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) :
    let f := labelWeight S w (fun y J => ψ (labels D c y (S ∪ J)))
    Integrable (fun x => f x (D.activePrimes S x)) (vectorLaw K (n+1)) := by
  intro f
  have hband (Y : ℝ) : Integrable (bandCost D S Y) (vectorLaw K (n+1)) := by
    unfold bandCost
    exact integrable_finsetSum _ fun I _ => (integrable_const _).indicator (D.recordEvent_measurable S I)
  have hm : AEStronglyMeasurable (fun x => f x (D.activePrimes S x)) (vectorLaw K (n+1)) := by
    apply aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter ℝ)
      (fun Y => ((corrected_integral D S c t hn he hc w hp ψ Y).1.sub (hband Y)).1)
    filter_upwards [D.record_ae hn he] with x _
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop (size D S x (D.activePrimes S x))] with Y hy
    have e := D.weightError_of_small S Y f x hy
    rw [weightError,ENNReal.ofReal_eq_zero,abs_nonpos_iff,sub_eq_zero] at e
    change f x (D.activePrimes S x) = upper D S Y f x - bandCost D S Y x
    rw [upper,add_sub_cancel_right]
    exact e
  refine (integrable_const (1:ℝ)).mono' hm (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (label_range S w hw _ (fun _ _ => hψ _) x _).1]
  exact (label_range S w hw _ (fun _ _ => hψ _) x _).2


theorem projected_tail (hn : 0 < n) (he : 0 < e) (hc : 0 < c)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (hp : ∀ (T : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1)) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (D.selectedIdeal S x T) → D.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x T) c v) →
      w v (x v) = w v (y v)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ∀ (A : Labels K (n+1) c → Set (Index (n+1) K → ℝ))
        (B : Set (Index (n+1) K → ℝ)), volume B ≠ ⊤ → (∀ l, A l ⊆ B) →
      let ψ := fun y J => volumeRatio c A B (labels D c y (S ∪ J))
      let f := labelWeight S w ψ
      let L := volume.real B / ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1)
      |projectedTotal D S c w Y (projectedRegion D S c A) B (projectedMain S c t) -
        L * ∫ x, f x (D.activePrimes S x) ∂vectorLaw K (n+1)| ≤ L * (C/Y^(1/(8*e):ℝ)) := by
  obtain ⟨C,hC,h⟩ := upper_integral (K:=K) D S hn he
  refine ⟨C,hC,fun Y hY A B hB hA => ?_⟩
  intro ψ f L
  have hψ : ∀ l, 0 ≤ volumeRatio c A B l ∧ volumeRatio c A B l ≤ 1 :=
    fun l => ⟨(ratio_range c A B hB hA l).1,(ratio_range c A B hB hA l).2.1⟩
  have hL : 0 ≤ L := div_nonneg measureReal_nonneg (pow_nonneg (ZLattice.covolume_pos _ _).le _)
  have hf := active_integrable D S c t hn he hc w hw hp _ hψ
  have hu := (corrected_integral D S c t hn he hc w hp (volumeRatio c A B) Y).1
  rw [projected_integral D S c t hn he hc w hp A B hB hA Y]
  change |L * _ - L * _| ≤ _
  rw [←mul_sub,abs_mul,abs_of_nonneg hL]
  apply mul_le_mul_of_nonneg_left _ hL
  rw [←integral_sub hu hf,←Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  have h' := h Y hY f (fun x J => by
    obtain ⟨h₁,h₂⟩ := label_range S w hw _ (fun _ _ => hψ _) x J
    rw [abs_of_nonneg h₁]
    exact h₂)
  simp only [Real.norm_eq_abs]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h').trans_eq (ENNReal.toReal_ofReal (by
    have hy := zero_lt_one.trans_le hY
    positivity))


theorem projected_upper (hBW : BarroeroWidmerProjectionInput)
    (ht : ∀ᶠ v in Filter.cofinite, t v = 1)
    (L : CubicWeilFinite.Ideals (n+1) K)
    (hL : ∀ x : Fin (n+1) → K,
      (∀ v, localVectorIntegral v (twist t v (algebraMap K (LocalField v) ∘ x))) ↔
      (fun i => mixedEmbedding K (x i)) ∈ lattice L)
    (hvol : ZLattice.covolume (lattice L) = ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1))
    (R : ℝ) (hR : 1 ≤ R) (hn : 0 < n) (he : 0 < e) (hde : 6*(n+1) = 5*e)
    {P W : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F : (P × (Index (n+1) K → ℝ)) × W → Prop) (hF : RealExpRegion _ F)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1) (hc : 0 < c)
    (hp : ∀ (T : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1)) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (D.selectedIdeal S x T) → D.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x T) c v) →
      w v (x v) = w v (y v)) (δ : ℝ) (hd : 0 < δ)
    (hs : δ*(2*c*(n+1)+3:ℕ) < κ e (Module.finrank ℚ K)/2) :
    ∃ C E : ℝ, 0 ≤ C ∧ 0 ≤ E ∧ ∀ Z ε Y : ℝ, 1 ≤ Z → 0 ≤ ε →
      5*(n+1:ℕ)*ε ≤ 1/(2*(Module.finrank ℚ K:ℝ)) → 1 ≤ Y → Y^2 ≤ Z^δ →
      ∀ (p : Labels K (n+1) c → P) (q : P),
      (∀ a, (a = q ∨ ∃ l, a = p l) → ∀ x, (∃ w, F ((a,x),w)) →
        ∀ i, |x i| ≤ R * Z^(boxExponent e (Module.finrank ℚ K) ε)) →
      let A := fun l => {x | ∃ w, F ((p l,x),w)}
      let B := {x | ∃ w, F ((q,x),w)}
      volume B ≠ ⊤ → (∀ l, A l ⊆ B) →
      let ψ := fun y J => volumeRatio c A B (labels D c y (S ∪ J))
      let f := labelWeight S w ψ
      let V := volume.real B / ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1)
      projectedTotal D S c w Y (projectedRegion D S c A) B (projectedCount S c t) ≤
        V * (∫ x, f x (D.activePrimes S x) ∂vectorLaw K (n+1)) +
        C * Z^(5/6-κ e (Module.finrank ℚ K)/2+δ) + V * (E/Y^(1/(8*e):ℝ)) := by
  obtain ⟨C,hC,h⟩ := projected_count_error D S c t hBW ht L hL hvol R hR he hde F hF w hw δ hd hs
  obtain ⟨E,hE,h'⟩ := projected_tail D S c t hn he hc w hw hp
  refine ⟨C,E,hC,hE,fun Z ε Y hz hε hsmall hy hδ p q hbox => ?_⟩
  intro A B hB hA ψ f V
  let p' := fun I (z : Cylinders S I c (n+1)) =>
    p (labels D c (lift D S I c z.2) (S ∪ z.1.val))
  have h₁ := le_abs_self _ |>.trans (h Z ε Y hz hε hsmall hy hδ p' q (fun a ha =>
    hbox a (by rcases ha with ha|⟨I,z,hz⟩; exact Or.inl ha; exact Or.inr ⟨_,hz⟩)))
  have h₂ := le_abs_self _ |>.trans (h' Y hy A B hB hA)
  exact (sub_le_iff_le_add.mp h₁).trans (by
    rw [add_comm]
    refine (add_le_add_left (sub_le_iff_le_add.mp h₂) _).trans_eq ?_
    ring)

end SelmerRank.HigherRecord
