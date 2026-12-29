import SelmerRank.HigherWindowCore
import SelmerRank.HigherActiveTransfer

/-! A common archimedean box controls both the translated rational
points and all the projected residue cylinders. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilLattice HomogeneousDiscriminant CubicWeilFinite
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K] {n e : ℕ} {J : Type} [Fintype J]
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K)) (c : ℕ)
    (t : Data (n+1) K)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    {P V : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (F : (P × (Index (n+1) K → ℝ)) × V → Prop)

theorem active_core (hBW : BarroeroWidmerProjectionInput)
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
    (b ε s : ℝ) (hs : WindowPowers (n+1) e (Module.finrank ℚ K) c b ε s)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (μ : ℝ≥0∞) (hμ : μ ≠ ⊤) (hμ' : μ ≠ 0)
    (empty : P) (hEmpty : region F empty = ∅) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : ℝ, 1 ≤ Z →
      ∀ (p : J → Labels K (n+1) c → P) (q : J → P),
      (∀ j l, region F (p j l) ⊆ region F (q j)) →
      (∀ j x, x ∈ region F (q j) → ∀ i, |x i| ≤ R * Z^(boxExponent e (Module.finrank ℚ K) ε)) →
      (∀ x : GlobalTwistedVectors (twist t), ∀ j, embedding x.val ∈ region F (q j) →
        RegularVector D (globalRecord t x)) →
      ∀ M : ℝ, 0 ≤ M →
      let A := fun j l => region F (p j l)
      let B := fun j => region F (q j)
      (∫ x, localProduct S w x (D.activePrimes S x) *
        (∑ j, a j * volume.real (A j (labels D c x (S ∪ D.activePrimes S x)))) ∂vectorLaw K (n+1)) /
        ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1) = μ.toReal * M →
      ∀ u : ℝ≥0∞, ∀ L₀ : ℝ, 0 ≤ L₀ →
        (∀ T : Finset (GlobalTwistedVectors (twist t)),
          (∀ z, (∀ i, |embedding z.val i| ≤ R * Z^(boxExponent e (Module.finrank ℚ K) ε)) → z ∈ T) →
          ∃ E : ℝ, 0 ≤ E ∧ E + (∑ z ∈ T, ∑ j, a j * largeWeight D S t (Z^b) (B j) z) ≤ L₀ ∧
            u = ENNReal.ofReal ((∑ z ∈ T, weightedActive D S c t w a A z) - E)) →
      |u.toReal - μ.toReal * M| ≤ μ.toReal * (C * Z^s) + L₀ := by
  obtain ⟨C,hC,h⟩ := weighted_active_signed D S c t w F hBW ht L hL hvol R hR hn he hde hF hw hc hp
    _ b ε s (by have := hs.positive; positivity) hs.saving hs.positive rfl hs.eps_pos.le
    hs.box hs.band hs.projection hs.tail a ha μ hμ hμ' empty hEmpty
  refine ⟨C,hC,fun Z hz p q hA hbox hr M => ?_⟩
  intro hM₀ A B hM u L₀ hL₀ hu
  have hZ := zero_lt_one.trans_le hz
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨T,hT⟩ := candidate_box t L hL _ (mul_nonneg hR'.le (Real.rpow_nonneg hZ.le _))
  obtain ⟨E,hE,h₀,heq⟩ := hu T (fun z => (hT z).mpr)
  have ha' := h Z hz p q hA hbox hr T (fun z j hj => (hT z).mpr (hbox j _ hj))
  dsimp only at ha'
  rw [hM] at ha'
  rw [heq,ENNReal.toReal_ofReal']
  apply (abs_le.mpr _)
  have hm := mul_nonneg (ENNReal.toReal_nonneg (a:=μ)) hM₀
  have hle := abs_le.mp ha'
  have hlarge : 0 ≤ ∑ z ∈ T, ∑ j, a j * largeWeight D S t (Z^b) (B j) z :=
    Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (by unfold largeWeight; split <;> simp)
  constructor
  · linarith [le_max_left ((∑ z ∈ T, weightedActive D S c t w a A z) - E) 0]
  · rw [←max_sub_sub_right]
    apply max_le
    · linarith
    · linarith


end SelmerRank.HigherRecord
