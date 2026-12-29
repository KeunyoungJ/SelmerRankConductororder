import SelmerRank.HigherSignedWindow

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
variable {J : Type} [Fintype J]
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    {P W : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F : (P × (Index (n+1) K → ℝ)) × W → Prop)


def weightedActive (a : J → ℝ) (A : J → Labels K (n+1) c → Set (Index (n+1) K → ℝ))
    (x : GlobalTwistedVectors (twist t)) :=
  ∑ j, a j * activeWeight D S c t w (A j) x

theorem weighted_active_error (hw : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) (Y : ℝ) (hY : 0 < Y)
    (A : J → Labels K (n+1) c → Set (Index (n+1) K → ℝ))
    (B : J → Set (Index (n+1) K → ℝ)) (hA : ∀ j l, A j l ⊆ B j)
    (T : Finset (GlobalTwistedVectors (twist t)))
    (hr : ∀ x j, embedding x.val ∈ B j → RegularVector D (globalRecord t x)) :
    |(∑ x ∈ T, weightedActive D S c t w a A x) - ∑ x ∈ T, weightedWindow D S c t w a Y A B x| ≤
      (∑ x ∈ T, ∑ j, a j * largeWeight D S t Y (B j) x) +
        2 * ∑ x ∈ T, weightedWindow D S c t w a Y (fun _ _ => ∅) B x := by
  unfold weightedActive weightedWindow
  rw [←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [←Finset.sum_sub_distrib, Finset.mul_sum,←Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [←mul_sub,abs_mul,abs_of_nonneg (ha j),abs_sub_comm,←mul_assoc, mul_comm 2, mul_assoc,←mul_add]
  exact mul_le_mul_of_nonneg_left (window_abs D S c t w hw Y hY (A j) (B j) (hA j) x (hr x j)) (ha j)

theorem weighted_active_signed (hBW : BarroeroWidmerProjectionInput)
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
    (μ : ℝ≥0∞) (hμ : μ ≠ ⊤) (hμ' : μ ≠ 0)
    (empty : P) (hEmpty : region F empty = ∅) :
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
      |(∑ x ∈ T, weightedActive D S c t w a A x) -
        (∫ x, localProduct S w x (D.activePrimes S x) *
        (∑ j, a j * volume.real (A j (labels D c x (S ∪ D.activePrimes S x)))) ∂vectorLaw K (n+1)) /
        ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1)| ≤ μ.toReal * (C * Z^s) +
          ∑ x ∈ T, ∑ j, a j * largeWeight D S t (Z^b) (B j) x := by
  obtain ⟨C,hC,h⟩ := weighted_window_signed D S c t w F hBW ht L hL hvol R hR hn he hde hF hw hc hp
    δ b ε s hd hs hb hδ hε hsmall hsmall' hs₁ hs₂ a ha μ hμ hμ'
  refine ⟨3*C,by positivity,fun Z hz p q hA hbox hr T hT => ?_⟩
  have h₁ := h Z hz p q hA hbox hr T hT
  have h₂ := h Z hz (fun _ _ => empty) q (fun _ _ => by rw [hEmpty]; exact Set.empty_subset _) hbox hr T hT
  simp only [hEmpty,measureReal_empty,mul_zero,Finset.sum_const_zero,integral_zero,zero_div,sub_zero] at h₂
  have h₃ := weighted_active_error D S c t w hw a ha (Z^b)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hz) _) _ _ hA T hr
  refine (abs_sub_le _ _ _).trans ((add_le_add h₃ h₁).trans ?_)
  have hb' := (le_abs_self _).trans h₂
  linarith

end SelmerRank.HigherRecord
