import SelmerRank.HigherWindowBound
import SelmerRank.HigherShellTransfer

/-! Absolute error estimates for the signed finite projection and its weighted sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherWeilLattice HomogeneousDiscriminant CubicWeilFinite HigherSiegel
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K)) (c : ℕ)
    (t : Data (n+1) K)
theorem projected_signed (hBW : BarroeroWidmerProjectionInput)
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
      |projectedTotal D S c w Y (projectedRegion D S c A) B (projectedCount S c t) -
        V * (∫ x, f x (D.activePrimes S x) ∂vectorLaw K (n+1))| ≤
        C * Z^(5/6-κ e (Module.finrank ℚ K)/2+δ) + V * (E/Y^(1/(8*e):ℝ)) := by
  obtain ⟨C,hC,h⟩ := projected_count_error D S c t hBW ht L hL hvol R hR he hde F hF w hw δ hd hs
  obtain ⟨E,hE,h'⟩ := projected_tail D S c t hn he hc w hw hp
  refine ⟨C,E,hC,hE,fun Z ε Y hz hε hsmall hy hδ p q hbox => ?_⟩
  intro A B hB hA ψ f V
  let p' := fun I (z : Cylinders S I c (n+1)) =>
    p (labels D c (lift D S I c z.2) (S ∪ z.1.val))
  have h₁ := h Z ε Y hz hε hsmall hy hδ p' q (fun a ha =>
    hbox a (by rcases ha with ha|⟨I,z,hz⟩; exact Or.inl ha; exact Or.inr ⟨_,hz⟩))
  have h₂ := h' Y hy A B hB hA
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)


variable {J : Type} [Fintype J]
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    {P W : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F : (P × (Index (n+1) K → ℝ)) × W → Prop)

theorem weighted_window_signed (hBW : BarroeroWidmerProjectionInput)
    (ht : ∀ᶠ v in Filter.cofinite, t v = 1)
    (L : CubicWeilFinite.Ideals (n+1) K)
    (hL : ∀ x : Fin (n+1) → K,
      (∀ v, localVectorIntegral v (twist t v (algebraMap K (LocalField v) ∘ x))) ↔
      (fun i => mixedEmbedding K (x i)) ∈ lattice L)
    (hvol : ZLattice.covolume (lattice L) = ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1))
    (R : ℝ) (hR : 1 ≤ R) (hn : 0 < n) (he : 0 < e) (hde : 6*(n+1) = 5*e)
    (hF : RealExpRegion _ F)
    (hw : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1) (hc : 0 < c)
    (hp : ∀ (U : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1)) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (D.selectedIdeal S x U) → D.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x U) c v) →
      w v (x v) = w v (y v))
    (δ b ε s : ℝ) (hd : 0 < δ) (hs : δ*(2*c*(n+1)+3:ℕ) < κ e (Module.finrank ℚ K)/2)
    (hb : 0 < b) (hδ : 2*b = δ) (hε : 0 ≤ ε)
    (hsmall : 5*(n+1:ℕ)*ε ≤ 1/(2*(Module.finrank ℚ K:ℝ)))
    (hsmall' : 5*(n+1:ℕ)*ε ≤ b/16)
    (hs₁ : 5/6-κ e (Module.finrank ℚ K)/2+δ ≤ s) (hs₂ : 5/6-b/(16*e) ≤ s)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (μ : ℝ≥0∞) (hμ : μ ≠ ⊤) (hμ' : μ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : ℝ, 1 ≤ Z →
      ∀ (p : J → Labels K (n+1) c → P) (q : J → P),
      (∀ j l, region F (p j l) ⊆ region F (q j)) →
      (∀ j x, x ∈ region F (q j) → ∀ i, |x i| ≤ R * Z^(boxExponent e (Module.finrank ℚ K) ε)) →
      (∀ x : GlobalTwistedVectors (twist t), ∀ j, embedding x.val ∈ region F (q j) →
        RegularVector D (globalRecord t x)) →
      ∀ (T : Finset (GlobalTwistedVectors (twist t))),
      (∀ x j, embedding x.val ∈ region F (q j) → x ∈ T) →
      let A := fun j l => region F (p j l)
      let B := fun j => region F (q j)
      |(∑ x ∈ T, weightedWindow D S c t w a (Z^b) A B x) -
        (∫ x, localProduct S w x (D.activePrimes S x) *
        (∑ j, a j * volume.real (A j (labels D c x (S ∪ D.activePrimes S x)))) ∂vectorLaw K (n+1)) /
        ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1)| ≤ μ.toReal * (C * Z^s) := by
  obtain ⟨C,E,hC,hE,h⟩ := projected_signed D S c t hBW ht L hL hvol R hR hn he hde F hF w hw hc hp δ hd hs
  let G := (2*R)^((n+1)*Module.finrank ℚ K) / ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1) * E
  have hG : 0 ≤ G := by
    have hR' := zero_lt_one.trans_le hR
    have := ZLattice.covolume_pos (mixedEmbedding.integerLattice K)
    unfold G
    positivity
  refine ⟨(∑ j, a j * (C + G)) / μ.toReal,div_nonneg (Finset.sum_nonneg
    (fun j _ => mul_nonneg (ha j) (add_nonneg hC hG))) ENNReal.toReal_nonneg,
    fun Z hz p q hA hbox hr T hT => ?_⟩
  intro A B
  have hZ := zero_lt_one.trans_le hz
  have hy : 1 ≤ Z^b := Real.one_le_rpow hz hb.le
  have hy' : (Z^b)^2 ≤ Z^δ := by rw [←Real.rpow_mul_natCast hZ.le, Nat.cast_ofNat, mul_comm, hδ]
  have hv (j) := volume_cost he hde (B j) R Z ε b E hR hz hsmall' hE (hbox j)
  rw [weighted_window_eq D S c t w hc hp a _ A B hA T hT hr]
  rw [← window_main_eq D S c t w A B hn he hc hw hp hA (fun j => (hv j).1)]
  unfold windowMain
  rw [← Finset.sum_sub_distrib, ← mul_assoc, mul_div_cancel₀ _ (ENNReal.toReal_pos hμ' hμ).ne',
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hx := h Z ε (Z^b) hz hε hsmall hy hy' (p j) (q j) (fun u hu x hx => by
      rcases hu with rfl | ⟨l,rfl⟩
      · exact hbox j x hx
      · exact hbox j x (hA j l hx)) (hv j).1 (hA j)
  rw [← mul_sub, abs_mul, abs_of_nonneg (ha j), mul_assoc (a j) (C+G), add_mul C G]
  refine mul_le_mul_of_nonneg_left (hx.trans (add_le_add (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hz hs₁) hC) ((hv j).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hz hs₂) hG)))) (ha j)


theorem truncated_abs (x : AdelicVectors K (n+1)) (Y : ℝ) (hY : 0 < Y)
    (f : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (hf : ∀ T, 0 ≤ f x T ∧ f x T ≤ 1) :
    |D.truncatedWeight S Y f x - f x (D.activePrimes S x)| ≤
      (if size D S x (D.activePrimes S x) ≤ Y then 0 else 1) + correction D S x Y := by
  let A := D.activePrimes S x
  let N := size D S x
  change |(∑ T ∈ small A N Y, recordDifference (f x) T) - f x A| ≤
    (if N A ≤ Y then 0 else 1) + ∑ J ∈ band A N Y, (3:ℝ)^J.card
  have hB : 0 ≤ ∑ J ∈ band A N Y, (3:ℝ)^J.card := Finset.sum_nonneg fun _ _ => by positivity
  by_cases hA : N A ≤ Y
  · have h : small A N Y = A.powerset :=
      Finset.filter_eq_self.mpr fun _ ht => (Nat.cast_le.mpr (D.selectedIdeal_norm_mono S x
        (Finset.mem_powerset.mp ht))).trans hA
    rw [h,recordDifference_exact,sub_self,abs_zero,ite_eq_left hA,zero_add]
    exact hB
  rw [ite_eq_right hA]
  rcases small_or_extend A N Y hY (fun _ => Nat.cast_nonneg _) (fun _ _ h =>
    Nat.cast_le.mpr (D.selectedIdeal_norm_mono S x h)) (size_insert D S x) with ⟨Q,hQ⟩|h
  · rw [hQ,recordDifference_exact]
    exact (abs_le.mpr ⟨by linarith [(hf Q).1,(hf A).2],by linarith [(hf Q).2,(hf A).1]⟩).trans
      (le_add_of_nonneg_right hB)
  · have he := (Finset.abs_sum_le_sum_abs (recordDifference (f x)) (small A N Y)).trans
      ((Finset.sum_le_sum fun T _ => recordDifference_abs (f x) T
        (fun J _ => abs_le.mpr ⟨by linarith [(hf J).1],(hf J).2⟩)).trans (cover _ _ h))
    rw [add_comm]
    exact (abs_sub _ _).trans (add_le_add he ((abs_of_nonneg (hf A).1).trans_le (hf A).2))


theorem upper_abs (x : AdelicVectors K (n+1)) (Y : ℝ) (hY : 0 < Y)
    (f : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (hf : ∀ T, 0 ≤ f x T ∧ f x T ≤ 1) (hx : RegularVector D x) :
    |upper D S Y f x - f x (D.activePrimes S x)| ≤
      (if size D S x (D.activePrimes S x) ≤ Y then 0 else 1) + 2 * bandCost D S Y x := by
  rw [upper,add_sub_right_comm,two_mul,← add_assoc]
  refine (abs_add_le _ _).trans (add_le_add ((truncated_abs D S x Y hY f hf).trans
    (add_le_add le_rfl (correction_le D S Y x hx.1 hx.2))) ?_)
  exact (abs_of_nonneg (band_nonneg D S Y x)).le

def activeWeight (A : Labels K (n+1) c → Set (Index (n+1) K → ℝ))
    (x : GlobalTwistedVectors (twist t)) :=
  let y := globalRecord t x
  let U := D.activePrimes S y
  localProduct S w y U * (if embedding x.val ∈ A (labels D c y (S ∪ U)) then 1 else 0)

def largeWeight (Y : ℝ) (B : Set (Index (n+1) K → ℝ))
    (x : GlobalTwistedVectors (twist t)) : ℝ :=
  if embedding x.val ∈ B ∧ Y < size D S (globalRecord t x) (D.activePrimes S (globalRecord t x))
  then 1 else 0

theorem window_abs (hw : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1) (Y : ℝ) (hY : 0 < Y)
    (A : Labels K (n+1) c → Set (Index (n+1) K → ℝ)) (B : Set (Index (n+1) K → ℝ))
    (hA : ∀ l, A l ⊆ B) (x : GlobalTwistedVectors (twist t))
    (hr : embedding x.val ∈ B → RegularVector D (globalRecord t x)) :
    |windowWeight D S c t w Y A B x - activeWeight D S c t w A x| ≤
      largeWeight D S t Y B x + 2 * windowWeight D S c t w Y (fun _ => ∅) B x := by
  by_cases hx : embedding x.val ∈ B
  · have h := upper_abs D S (globalRecord t x) Y hY
      (labelWeight S w (fun y U => if embedding x.val ∈ A (labels D c y (S ∪ U)) then 1 else 0))
      (label_range S w hw _ (fun _ _ => by split <;> simp) _) (hr hx)
    rw [windowWeight,windowWeight,ite_eq_left hx,ite_eq_left hx,largeWeight]
    simp only [hx,true_and]
    have h₀ : upper D S Y (labelWeight S w (fun _ _ =>
        if embedding x.val ∈ (∅ : Set (Index (n+1) K → ℝ)) then 1 else 0)) (globalRecord t x) =
        bandCost D S Y (globalRecord t x) := by
      simp [upper,truncatedWeight,recordDifference,labelWeight]
    simp only [Set.notMem_empty,ite_false] at h₀ ⊢
    rw [h₀]
    by_cases he : size D S (globalRecord t x) (D.activePrimes S (globalRecord t x)) ≤ Y
    · rw [ite_eq_left he] at h
      rw [ite_eq_right (not_lt.mpr he)]
      exact h
    rw [ite_eq_right he] at h
    rw [ite_eq_left (lt_of_not_ge he)]
    exact h
  have h : ∀ l, embedding x.val ∉ A l := fun l hl => hx (hA l hl)
  simp [windowWeight,activeWeight,largeWeight,hx,h]

end SelmerRank.HigherRecord
