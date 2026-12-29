import SelmerRank.HigherWindowWeighted

/-! Uniform projection error for a finite family of nonnegative
weighted archimedean windows, with a single graph for all labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherWeilLattice HomogeneousDiscriminant CubicWeilFinite HigherSiegel
variable {K : Type} [Field K] [NumberField K] {n e : ℕ} {J : Type} [Fintype J]
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K)) (c : ℕ)
    (t : Data (n+1) K)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    {P W : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F : (P × (Index (n+1) K → ℝ)) × W → Prop)

def region (p : P) := {x | ∃ y, F ((p,x),y)}

def weightedWindow (a : J → ℝ) (Y : ℝ)
    (A : J → Labels K (n+1) c → Set (Index (n+1) K → ℝ))
    (B : J → Set (Index (n+1) K → ℝ)) (x : GlobalTwistedVectors (twist t)) :=
  ∑ j, a j * windowWeight D S c t w Y (A j) (B j) x


theorem weighted_window_nonneg (hw : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) (Y : ℝ) (hY : 0 < Y)
    (A : J → Labels K (n+1) c → Set (Index (n+1) K → ℝ))
    (B : J → Set (Index (n+1) K → ℝ)) (x : GlobalTwistedVectors (twist t))
    (hr : ∀ j, embedding x.val ∈ B j → RegularVector D (globalRecord t x)) :
    0 ≤ weightedWindow D S c t w a Y A B x :=
  Finset.sum_nonneg fun j _ => mul_nonneg (ha j)
    (window_nonneg D S c t w hw Y hY (A j) (B j) x (hr j))

theorem weighted_window_eq (hc : 0 < c)
    (hp : ∀ (U : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1)) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (D.selectedIdeal S x U) → D.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x U) c v) →
      w v (x v) = w v (y v))
    (a : J → ℝ) (Y : ℝ)
    (A : J → Labels K (n+1) c → Set (Index (n+1) K → ℝ))
    (B : J → Set (Index (n+1) K → ℝ)) (hA : ∀ j l, A j l ⊆ B j)
    (T : Finset (GlobalTwistedVectors (twist t)))
    (hT : ∀ x j, embedding x.val ∈ B j → x ∈ T)
    (hr : ∀ x j, embedding x.val ∈ B j → RegularVector D (globalRecord t x)) :
    (∑ x ∈ T, weightedWindow D S c t w a Y A B x) =
    ∑ j, a j * projectedTotal D S c w Y (projectedRegion D S c (A j)) (B j)
      (projectedCount S c t) := by
  unfold weightedWindow
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [projected_exact D S c t T hc w hp Y (A j) (B j) (hA j) (fun x => hT x j)
    (fun x => hr x j),Finset.mul_sum]


theorem weighted_window_bound (hBW : BarroeroWidmerProjectionInput)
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
      ∀ M : ℝ,
      let A := fun j l => region F (p j l)
      let B := fun j => region F (q j)
      (∫ x, localProduct S w x (D.activePrimes S x) *
        (∑ j, a j * volume.real (A j (labels D c x (S ∪ D.activePrimes S x)))) ∂vectorLaw K (n+1)) /
        ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1) ≤ μ.toReal * M →
      (∑ x ∈ T, weightedWindow D S c t w a (Z^b) A B x) ≤ μ.toReal * (M + C * Z^s) := by
  obtain ⟨C,E,hC,hE,h⟩ := projected_upper D S c t hBW ht L hL hvol R hR hn he hde F hF w hw hc hp δ hd hs
  let G := (2*R)^((n+1)*Module.finrank ℚ K) / ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1) * E
  have hG : 0 ≤ G := by
    have hR' := zero_lt_one.trans_le hR
    have := ZLattice.covolume_pos (mixedEmbedding.integerLattice K)
    unfold G
    positivity
  refine ⟨(∑ j, a j * (C + G)) / μ.toReal,div_nonneg (Finset.sum_nonneg
    (fun j _ => mul_nonneg (ha j) (add_nonneg hC hG))) ENNReal.toReal_nonneg,
    fun Z hz p q hA hbox hr T hT M => ?_⟩
  intro A B hM
  have hZ := zero_lt_one.trans_le hz
  have hy : 1 ≤ Z^b := Real.one_le_rpow hz hb.le
  have hy' : (Z^b)^2 ≤ Z^δ := by rw [←Real.rpow_mul_natCast hZ.le, Nat.cast_ofNat, mul_comm, hδ]
  have hv (j) := volume_cost he hde (B j) R Z ε b E hR hz hsmall' hE (hbox j)
  rw [weighted_window_eq D S c t w hc hp a _ A B hA T hT hr]
  refine pointwise_error a ha (fun _ => C + G) Z s _ (windowMain D S c w A B)
    (fun j => ?_) μ hμ hμ' M ?_
  · have hx := h Z ε (Z^b) hz hε hsmall hy hy' (p j) (q j) (fun u hu x hx => by
      rcases hu with rfl | ⟨l,rfl⟩
      · exact hbox j x hx
      · exact hbox j x (hA j l hx)) (hv j).1 (hA j)
    rw [add_mul,←add_assoc]
    exact hx.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hz hs₁) hC)) ((hv j).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hz hs₂) hG)))
  · rw [window_main_eq D S c t w A B hn he hc hw hp hA (fun j => (hv j).1)]
    exact hM

end SelmerRank.HigherRecord
