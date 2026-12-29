import SelmerRank.QuarticShellWindowBounds

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical NumberField BigOperators

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]

/-- Signed deviation on one actual transformed residue cylinder. -/
def quarticCylinderDeviation (q : QuarticAdelicClass K) (S : Finset (FinitePrime K))
    (n : S → ℕ) (r : TwistedResidueTuple S n 5) (U : Set (ArchQuarticMixed K)) : ℝ :=
  let β := quarticNormalizedVectorChange q
  (Nat.card (quarticResidueArchPointSet q S n r U):ℝ) -
    (volume.real U / ZLattice.covolume (quarticCoefficientLattice q)) *
      (twistedVectorLaw β).real (twistedResidue β S n ⁻¹' {r})

theorem quarticCylinderDeviation_eq (q : QuarticAdelicClass K) (S : Finset (FinitePrime K))
    (n : S → ℕ) (r : TwistedResidueTuple S n 5) (U : Set (ArchQuarticMixed K)) :
    quarticCylinderDeviation q S n r U =
      (Nat.card (quarticResidueArchPointSet q S n r U):ℝ) -
        volume.real U / ((ZLattice.covolume (mixedEmbedding.integerLattice K))^5 *
          (Nat.card (TwistedResidueTuple S n 5):ℝ)) := by
  simp only [quarticCylinderDeviation,quarticCoefficientLattice_covolume,
    twistedResidue_mass_eq_card_inv,div_eq_mul_inv,mul_inv_rev]
  ring

variable {P D : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    {Ω : (P × ArchPair K) × D → Prop}

/-- The clipping and translation in quarticResidueArchPointSet_discrepancy put every
parameter fiber within the hypotheses of Theorem 1.3. The displayed growth hypothesis
is needed only to estimate projection volumes for the actual family. -/
theorem quarticShellWindow_discrepancy_fixed (hBW : BarroeroWidmerProjectionInput)
    (hΩ : RealExpRegion _ Ω) (a : IntegralContent K) (B : ℝ)
    (q : QuarticAdelicClass K) (σ b : ArchSectionLabels K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (FinitePrime K)) (n : S → ℕ) (r : TwistedResidueTuple S n 5)
      (t : P) (Z : ℝ) (hZ : 1 ≤ Z) (g : QuarticArchGroup K) (ρ : ℝ),
      0 ≤ ρ → 5*ρ ≤ quarticLatticeSaving K → quarticArchGrowth g B Z ρ →
      |quarticCylinderDeviation q S n r
        (quarticShellWindow Ω σ b a Z (zero_lt_one.trans_le hZ) g t)| ≤
        C * Z^(5/6-quarticLatticeSaving K) := by
  obtain ⟨R,hr,hbox⟩ := quarticShellWindow_box (P:=P) (D:=D) a B
  obtain ⟨C,hc,h⟩ := quarticResidueArchPointSet_discrepancy hBW q R hr _
    (quarticShellWindowGraph_definable hΩ σ b)
  refine ⟨C,hc,?_⟩
  intro S n r t Z hZ g ρ hρ hsmall hg
  have he := quarticShellWindow_eq Ω σ b a Z (zero_lt_one.trans_le hZ) g t
  rw [he]
  have hb := hbox Ω σ b Z (zero_lt_one.trans_le hZ) g ρ hg t
  rw [he] at hb
  exact h S n r (quarticShellParams a Z g t) Z ρ hZ hρ hsmall hb

/-- One constant works simultaneously for the full projective adelic class set,
all real sign vectors, all section labels and all local precisions. -/
theorem quarticShellWindow_discrepancy (hBW : BarroeroWidmerProjectionInput)
    (hΩ : RealExpRegion _ Ω) (a : IntegralContent K) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : QuarticAdelicClass K) (σ b : ArchSectionLabels K)
      (S : Finset (FinitePrime K)) (n : S → ℕ) (r : TwistedResidueTuple S n 5)
      (t : P) (Z : ℝ) (hZ : 1 ≤ Z) (g : QuarticArchGroup K) (ρ : ℝ),
      0 ≤ ρ → 5*ρ ≤ quarticLatticeSaving K → quarticArchGrowth g B Z ρ →
      |quarticCylinderDeviation q S n r
        (quarticShellWindow Ω σ b a Z (zero_lt_one.trans_le hZ) g t)| ≤
        C * Z^(5/6-quarticLatticeSaving K) := by
  let : Finite (QuarticAdelicClass K) := quarticAdelicClass_finite
  let I := QuarticAdelicClass K × ArchSectionLabels K × ArchSectionLabels K
  choose c hc hh using fun i : I =>
    quarticShellWindow_discrepancy_fixed hBW hΩ a B i.1 i.2.1 i.2.2
  let : Fintype I := Fintype.ofFinite _
  refine ⟨∑ i, c i,Finset.sum_nonneg fun i _ => hc i,?_⟩
  intro q σ b S n r t Z hZ g ρ hρ hsmall hg
  apply (hh (q,σ,b) S n r t Z hZ g ρ hρ hsmall hg).trans
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=c) (fun i _ => hc i) (Finset.mem_univ _))
    (Real.rpow_nonneg (zero_le_one.trans hZ) _)

theorem quarticShellWindow_discrepancy_compact (hBW : BarroeroWidmerProjectionInput)
    (hΩ : RealExpRegion _ Ω) (a : IntegralContent K) (G : Set (QuarticArchGroup K)) (hG : IsCompact G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : QuarticAdelicClass K) (σ b : ArchSectionLabels K)
      (S : Finset (FinitePrime K)) (n : S → ℕ) (r : TwistedResidueTuple S n 5)
      (t : P) (Z : ℝ) (hZ : 1 ≤ Z), ∀ g ∈ G,
      |quarticCylinderDeviation q S n r
        (quarticShellWindow Ω σ b a Z (zero_lt_one.trans_le hZ) g t)| ≤
        C * Z^(5/6-quarticLatticeSaving K) := by
  obtain ⟨B,_,hB⟩ := quarticArchGrowth_compact G hG
  obtain ⟨C,hC,h⟩ := quarticShellWindow_discrepancy hBW hΩ a B
  exact ⟨C,hC,fun q σ b S n r t Z hZ g hg =>
    h q σ b S n r t Z hZ g 0 le_rfl
      (by rw [mul_zero]; exact quarticLatticeSaving_pos.le) (hB g hg Z)⟩

end SelmerRank.QuarticPoint
