import SelmerRank.HigherBetaWindow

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

structure WindowPowers (d e N k : ℕ) (b ε s : ℝ) : Prop where
  positive : 0 < b
  small : b ≤ 1
  eps_pos : 0 < ε
  eps_small : ε ≤ 1/10
  exponent_pos : 0 < s
  exponent_small : s < 5/6
  saving : 2*b*(2*k*d+3:ℕ) < κ e N/2
  box : 5*d*ε ≤ 1/(2*(N:ℝ))
  band : 5*d*ε ≤ b/16
  projection : 5/6-κ e N/2+2*b ≤ s
  tail : 5/6-b/(16*e) ≤ s

theorem window_powers (d e N k : ℕ) (hd : 0 < d) (he : 0 < e) (hN : 0 < N) :
    ∃ b ε s, WindowPowers d e N k b ε s := by
  obtain ⟨δ,b,ε,s,_,h,hb,hb',rfl,hε,hε',hbox,hband,hs,hs',hproj,htail⟩ :=
    error_parameters d e N k hd he hN
  exact ⟨b,ε,s,hb,hb',hε,hε',hs,hs',h,hbox,hband,hproj,htail⟩


theorem window_core (hBW : BarroeroWidmerProjectionInput)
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
    (μ : ℝ≥0∞) (hμ : μ ≠ ⊤) (hμ' : μ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : ℝ, 1 ≤ Z →
      ∀ (p : J → Labels K (n+1) c → P) (q : J → P),
      (∀ j l, region F (p j l) ⊆ region F (q j)) →
      (∀ j x, x ∈ region F (q j) → ∀ i, |x i| ≤ R * Z^(boxExponent e (Module.finrank ℚ K) ε)) →
      (∀ x : GlobalTwistedVectors (twist t), ∀ j, embedding x.val ∈ region F (q j) →
        RegularVector D (globalRecord t x)) →
      ∀ M : ℝ,
      let A := fun j l => region F (p j l)
      let B := fun j => region F (q j)
      (∫ x, localProduct S w x (D.activePrimes S x) *
        (∑ j, a j * volume.real (A j (labels D c x (S ∪ D.activePrimes S x)))) ∂vectorLaw K (n+1)) /
        ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1) ≤ μ.toReal * M →
      ∀ u : ℝ≥0∞, (∀ T : Finset (GlobalTwistedVectors (twist t)),
        (∀ z, (∀ i, |embedding z.val i| ≤ R * Z^(boxExponent e (Module.finrank ℚ K) ε)) → z ∈ T) →
        u ≤ ENNReal.ofReal (∑ z ∈ T, weightedWindow D S c t w a (Z^b) A B z)) →
      u ≤ μ * ENNReal.ofReal (M + C * Z^s) := by
  obtain ⟨C,hC,h⟩ := weighted_window_bound D S c t w F hBW ht L hL hvol R hR hn he hde hF hw hc hp
    _ b ε s (by have := hs.positive; positivity) hs.saving hs.positive rfl hs.eps_pos.le
    hs.box hs.band hs.projection hs.tail a ha μ hμ hμ'
  refine ⟨C,hC,fun Z hz p q hA hbox hr M => ?_⟩
  intro A B hM u hu
  have hZ := zero_lt_one.trans_le hz
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨T,hT⟩ := candidate_box t L hL (R * Z^(boxExponent e (Module.finrank ℚ K) ε)) (by positivity)
  refine (hu T (fun z => (hT z).mpr)).trans ?_
  rw [← ENNReal.ofReal_toReal hμ,← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (h Z hz p q hA hbox hr T (fun z j h => (hT z).mpr (hbox j _ h)) M hM)

end SelmerRank.HigherRecord
