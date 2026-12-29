import SelmerRank.HigherCountError

/-! Projected lattice counts and their main terms on the same finite
residue cylinders as the signed upper bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField MeasureTheory Filter
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherWeilLattice HomogeneousDiscriminant CubicWeilFinite
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K)) (c : ℕ)
    (t : Data (n+1) K)

def projectedCount (I : NonzeroIntegralIdeal K) (r : Residues S I c (n+1))
    (U : Set (Index (n+1) K → ℝ)) :=
  (Nat.card {x : GlobalTwistedVectors (twist t) //
    twistedGlobalResidue (twist t) (places S I) (orders S I c) x = r ∧ embedding x.val ∈ U}:ℝ)

def projectedMain (I : NonzeroIntegralIdeal K) (r : Residues S I c (n+1))
    (U : Set (Index (n+1) K → ℝ)) :=
  volume.real U / (ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1)) *
    (twistedVectorLaw (twist t)).real (twistedResidue (twist t) (places S I) (orders S I c) ⁻¹' {r})

def projectedTotal (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (Y : ℝ) (A : ∀ I : NonzeroIntegralIdeal K, Cylinders S I c (n+1) → Set (Index (n+1) K → ℝ))
    (B : Set (Index (n+1) K → ℝ))
    (f : ∀ I : NonzeroIntegralIdeal K, Residues S I c (n+1) → Set (Index (n+1) K → ℝ) → ℝ) :=
  signedCount D S c w Y (fun I z => f I z.2 (A I z)) + bandCount D S c Y (fun I r => f I r B)

theorem projected_count_error (hBW : BarroeroWidmerProjectionInput)
    (ht : ∀ᶠ v in cofinite, t v = 1)
    (L : CubicWeilFinite.Ideals (n+1) K)
    (hL : ∀ x : Fin (n+1) → K,
      (∀ v, localVectorIntegral v (twist t v (algebraMap K (LocalField v) ∘ x))) ↔
      (fun i => mixedEmbedding K (x i)) ∈ lattice L)
    (hvol : ZLattice.covolume (lattice L) = ZLattice.covolume (mixedEmbedding.integerLattice K)^(n+1))
    (R : ℝ) (hR : 1 ≤ R) (he : 0 < e) (hde : 6*(n+1) = 5*e)
    {P W : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F : (P × (Index (n+1) K → ℝ)) × W → Prop) (hF : RealExpRegion _ F)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1) (δ : ℝ) (hd : 0 < δ)
    (hs : δ*(2*c*(n+1)+3:ℕ) < κ e (Module.finrank ℚ K)/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z ε Y : ℝ, 1 ≤ Z → 0 ≤ ε →
      5*(n+1:ℕ)*ε ≤ 1/(2*(Module.finrank ℚ K:ℝ)) → 1 ≤ Y → Y^2 ≤ Z^δ →
      ∀ (p : ∀ I : NonzeroIntegralIdeal K, Cylinders S I c (n+1) → P) (q : P),
      (∀ a, (a = q ∨ ∃ I z, a = p I z) → ∀ x, (∃ w, F ((a,x),w)) →
        ∀ i, |x i| ≤ R * Z^(boxExponent e (Module.finrank ℚ K) ε)) →
      let A := fun I z => {x | ∃ w, F ((p I z,x),w)}
      let B := {x | ∃ w, F ((q,x),w)}
      |projectedTotal D S c w Y A B (projectedCount S c t) -
       projectedTotal D S c w Y A B (projectedMain S c t)| ≤
        C * Z^(5/6-κ e (Module.finrank ℚ K)/2+δ) := by
  have hk : 0 < κ e (Module.finrank ℚ K) := by
    have hn : 0 < Module.finrank ℚ K := Module.finrank_pos
    unfold κ
    positivity
  obtain ⟨C,hC,h⟩ := count_error D S c w hw δ _ hd hk hs
  obtain ⟨E,hE,hd'⟩ := residue_bound t L hL hBW ht hvol R hR he hde F hF
  refine ⟨C*E,mul_nonneg hC hE,fun Z ε Y hz hε hsmall hy hδ p q hbox => ?_⟩
  refine h Z E Y hz hE hy hδ _ _ _ _ (fun I _ z => ?_) (fun I _ r => ?_)
  · exact hd' _ _ z.2 (p I z) Z ε hz hε hsmall (hbox _ (Or.inr ⟨I,z,rfl⟩))
  · exact hd' _ _ r q Z ε hz hε hsmall (hbox _ (Or.inl rfl))

end SelmerRank.HigherRecord
