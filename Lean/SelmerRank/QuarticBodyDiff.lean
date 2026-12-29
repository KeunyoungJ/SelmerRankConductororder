import SelmerRank.QuarticBodyExpansion

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open WeierstrassCurve Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Pointwise

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]


variable {P D : Type} (a : IntegralContent K) (S : Finset (FinitePrime K)) (c : ℕ)
  (Ω : (P × ArchPair K) × D → Prop) (u : QuarticBodyLabels K c → ℝ)
  (t : QuarticBodyLabels K c → P)

def quarticBodyCylinderMain (Y : ℝ) (Z : ℝ) (hZ : 0 < Z)
    (q : QuarticAdelicClass K) (g : QuarticArchGroup K) : ℝ :=
  let β := quarticNormalizedVectorChange q
  ∑ I ∈ (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset, ∑ᶠ z : QuarticRecordCylinders S I c,
    ∑ σ : ArchSectionLabels K, ∑ b : ArchSectionLabels K,
      quarticRecordCoefficient a S I c u z * (archSignStabilizer σ : ℝ)⁻¹ *
        ((volume.real (quarticShellWindow Ω σ b a Z hZ g (quarticRecordParameter S I c t z)) /
          ZLattice.covolume (quarticCoefficientLattice q)) * (twistedVectorLaw β).real
            (twistedResidue β (QuarticRecordPlaces S I) (quarticRecordOrders S I c) ⁻¹' {z.2}))

theorem quarticBodyTruncated_error (hc : quarticBodyPrecision a ≤ c) (Y : ℝ)
    (Z : ℝ) (hZ : 0 < Z) (q : QuarticAdelicClass K) (g : QuarticArchGroup K) :
    quarticBodySum a Z hZ q g (quarticBodyTruncated a S c Ω u t Y q) -
      quarticBodyCylinderMain a S c Ω u t Y Z hZ q g =
        ∑ I ∈ (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset, ∑ᶠ z : QuarticRecordCylinders S I c,
          quarticWeightedCylinderError Ω a S c q Z hZ g I z
            (quarticRecordCoefficient a S I c u z) (quarticRecordParameter S I c t z) := by
  rw [quarticBodyTruncated_sum a S c Ω u t hc,quarticBodyCylinderMain]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro I _
  let : Fintype (QuarticRecordCylinders S I c) := @Fintype.ofFinite _ (quarticRecordCylinders_finite S I c)
  rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [quarticWeightedCylinderError,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [quarticCylinderDeviation,mul_sub]

variable [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]

theorem quarticBodyTruncated_discrepancy (hBW : BarroeroWidmerProjectionInput)
    (hc : quarticBodyPrecision a ≤ c) (hΩ : RealExpRegion _ Ω) (B δ : ℝ)
    (hd : 0 < δ) (hsmall : δ*(2*c*5+3:ℕ) < quarticLatticeSaving K/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : QuarticAdelicClass K) (Z : ℝ) (hZ : 1 ≤ Z)
      (g : QuarticArchGroup K) (ρ : ℝ), 0 ≤ ρ → 5*ρ ≤ quarticLatticeSaving K →
      quarticArchGrowth g B Z ρ →
      ∀ (u : QuarticBodyLabels K c → ℝ) (t : QuarticBodyLabels K c → P), (∀ l, |u l| ≤ 1) →
      |quarticBodySum a Z (zero_lt_one.trans_le hZ) q g
        (quarticBodyTruncated a S c Ω u t (Z^δ) q) -
        quarticBodyCylinderMain a S c Ω u t (Z^δ) Z (zero_lt_one.trans_le hZ) q g| ≤
          C*Z^(5/6-quarticLatticeSaving K/2) := by
  obtain ⟨C,hC,h⟩ := quarticWeightedCylinderError_saving hBW hΩ a B S c δ hd hsmall
  refine ⟨C,hC,?_⟩
  intro q Z hZ g ρ hρ hsmall' hg u t hu
  rw [quarticBodyTruncated_error a S c Ω u t hc]
  exact h q Z hZ g ρ hρ hsmall' hg _ (fun _ hI => (Set.Finite.mem_toFinset _).mp hI)
    (fun I => quarticRecordCoefficient a S I c u) (fun I => quarticRecordParameter S I c t)
    (fun I _ => quarticRecordCoefficient_abs a S I c u hu)

theorem quarticBodyTruncated_average (hBW : BarroeroWidmerProjectionInput)
    (hc : quarticBodyPrecision a ≤ c) (hΩ : RealExpRegion _ Ω) (B δ : ℝ)
    (hd : 0 < δ) (hsmall : δ*(2*c*5+3:ℕ) < quarticLatticeSaving K/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : QuarticAdelicClass K) (Z : ℝ) (hZ : 1 ≤ Z)
      (G : Set (QuarticArchGroup K)), NullMeasurableSet G (quarticArchHaarMeasure K) →
      (∀ g ∈ G, ∃ ρ, 0 ≤ ρ ∧ 5*ρ ≤ quarticLatticeSaving K ∧ quarticArchGrowth g B Z ρ) →
      ∀ (u : QuarticBodyLabels K c → ℝ) (t : QuarticBodyLabels K c → P), (∀ l, |u l| ≤ 1) →
      (∫⁻ g in G, ENNReal.ofReal |quarticBodySum a Z (zero_lt_one.trans_le hZ) q g
        (quarticBodyTruncated a S c Ω u t (Z^δ) q) -
        quarticBodyCylinderMain a S c Ω u t (Z^δ) Z (zero_lt_one.trans_le hZ) q g|
        ∂quarticArchHaarMeasure K) ≤
          ENNReal.ofReal (C*Z^(5/6-quarticLatticeSaving K/2)) * quarticArchHaarMeasure K G := by
  obtain ⟨C,hC,h⟩ := quarticBodyTruncated_discrepancy a S c Ω hBW hc hΩ B δ hd hsmall
  refine ⟨C,hC,?_⟩
  intro q Z hZ G hG hg u t hu
  rw [←setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem₀ hG] with g hmem
  obtain ⟨ρ,hρ,hs,hb⟩ := hg g hmem
  exact ENNReal.ofReal_le_ofReal (h q Z hZ g ρ hρ hs hb u t hu)

end SelmerRank.QuarticPoint
