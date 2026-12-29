import SelmerRank.QuarticArchShellVolume

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option Elab.async false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical NumberField BigOperators

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticArchChart
variable {K : Type} [Field K] [NumberField K] {P D : Type}

def quarticWeightedCylinderCount (Ω : (P × ArchPair K) × D → Prop) (a : IntegralContent K)
    (S : Finset (FinitePrime K)) (c : ℕ) (q : QuarticAdelicClass K) (Z : ℝ) (hZ : 0 < Z)
    (g : QuarticArchGroup K) (I : NonzeroIntegralIdeal K) (z : QuarticRecordCylinders S I c)
    (w : ℝ) (t : P) : ℝ :=
  ∑ σ : ArchSectionLabels K, ∑ b : ArchSectionLabels K,
    w * (archSignStabilizer σ : ℝ)⁻¹ *
      (Nat.card (quarticResidueArchPointSet q (QuarticRecordPlaces S I)
        (quarticRecordOrders S I c) z.2 (quarticShellWindow Ω σ b a Z hZ g t)):ℝ)

def quarticWeightedCylinderMain (Ω : (P × ArchPair K) × D → Prop) (a : IntegralContent K)
    (S : Finset (FinitePrime K)) (c : ℕ) (q : QuarticAdelicClass K) (Z : ℝ)
    (I : NonzeroIntegralIdeal K) (z : QuarticRecordCylinders S I c) (w : ℝ) (t : P) : ℝ :=
  let β := quarticNormalizedVectorChange q
  let M := (archStandardMass K).toReal * ((1536:ℝ)^(Module.finrank ℚ K) *
    volume.real (shellBase Ω a Z t))
  w * (M / ZLattice.covolume (quarticCoefficientLattice q)) *
    (twistedVectorLaw β).real
      (twistedResidue β (QuarticRecordPlaces S I) (quarticRecordOrders S I c) ⁻¹' {z.2})

/-- In this form the main term is independent of the adelic class and of the translating group
element. Any dependence on the record itself enters through its weight, order and auxiliary cut. -/
theorem quarticWeightedCylinderMain_eq (Ω : (P × ArchPair K) × D → Prop) (a : IntegralContent K)
    (S : Finset (FinitePrime K)) (c : ℕ) (q : QuarticAdelicClass K) (Z : ℝ)
    (I : NonzeroIntegralIdeal K) (z : QuarticRecordCylinders S I c) (w : ℝ) (t : P) :
    quarticWeightedCylinderMain Ω a S c q Z I z w t=
      w * (archStandardMass K).toReal * (1536:ℝ)^(Module.finrank ℚ K) *
        volume.real (shellBase Ω a Z t) /
        ((ZLattice.covolume (mixedEmbedding.integerLattice K))^5 *
          (Nat.card (TwistedResidueTuple (QuarticRecordPlaces S I)
            (quarticRecordOrders S I c) 5):ℝ)) := by
  simp only [quarticWeightedCylinderMain,quarticCoefficientLattice_covolume,
    twistedResidue_mass_eq_card_inv,div_eq_mul_inv,mul_inv_rev]
  ring

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {Ω : (P × ArchPair K) × D → Prop}

theorem quarticWeightedCylinderError_eq (hΩ : RealExpRegion _ Ω) (a : IntegralContent K)
    (S : Finset (FinitePrime K)) (c : ℕ) (q : QuarticAdelicClass K) (Z : ℝ) (hZ : 0 < Z)
    (g : QuarticArchGroup K) (I : NonzeroIntegralIdeal K) (z : QuarticRecordCylinders S I c)
    (w : ℝ) (t : P) :
    quarticWeightedCylinderError Ω a S c q Z hZ g I z w t=
      quarticWeightedCylinderCount Ω a S c q Z hZ g I z w t -
        quarticWeightedCylinderMain Ω a S c q Z I z w t := by
  simp only [quarticWeightedCylinderError,quarticCylinderDeviation,
    quarticWeightedCylinderCount,quarticWeightedCylinderMain,mul_sub,Finset.sum_sub_distrib]
  rw [←shellWindow_sum_real hΩ a Z hZ g t]
  simp only [Finset.sum_div,Finset.mul_sum,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _=>Finset.sum_congr rfl fun b _=>?_
  ring

theorem quarticWeightedCylinderCount_saving (hBW : BarroeroWidmerProjectionInput)
    (hΩ : RealExpRegion _ Ω) (a : IntegralContent K) (B : ℝ)
    (S : Finset (FinitePrime K)) (c : ℕ) (δ : ℝ)
    (hd : 0 < δ) (hsmall : δ*(2*c*5+3:ℕ) < quarticLatticeSaving K/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : QuarticAdelicClass K) (Z : ℝ) (hZ : 1 ≤ Z)
      (g : QuarticArchGroup K) (ρ : ℝ), 0 ≤ ρ → 5*ρ ≤ quarticLatticeSaving K →
      quarticArchGrowth g B Z ρ →
      ∀ T : Finset (NonzeroIntegralIdeal K), (∀ I ∈ T, (I.val.absNorm:ℝ) ≤ Z^δ) →
      ∀ (w : ∀ I, QuarticRecordCylinders S I c → ℝ) (t : ∀ I, QuarticRecordCylinders S I c → P),
      (∀ I ∈ T, ∀ z, |w I z| ≤ 1) →
      |(∑ I ∈ T, ∑ᶠ z, quarticWeightedCylinderCount Ω a S c q Z (zero_lt_one.trans_le hZ)
          g I z (w I z) (t I z)) -
        ∑ I ∈ T, ∑ᶠ z, quarticWeightedCylinderMain Ω a S c q Z I z (w I z) (t I z)| ≤
        C * Z^(5/6-quarticLatticeSaving K/2) := by
  obtain ⟨C,hC,h⟩ := quarticWeightedCylinderError_saving hBW hΩ a B S c δ hd hsmall
  refine ⟨C,hC,?_⟩
  intro q Z hZ g ρ hρ hρ' hg T hT w t hw
  apply le_of_eq_of_le _ (h q Z hZ g ρ hρ hρ' hg T hT w t hw)
  congr 1
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _=>?_
  let : Finite (QuarticRecordCylinders S I c) := quarticRecordCylinders_finite S I c
  let : Fintype (QuarticRecordCylinders S I c) := Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype,quarticWeightedCylinderError_eq hΩ,Finset.sum_sub_distrib]

end SelmerRank.QuarticPoint
