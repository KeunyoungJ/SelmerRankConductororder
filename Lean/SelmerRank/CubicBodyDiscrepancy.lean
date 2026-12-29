import SelmerRank.CubicBodyCount

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical NumberField BigOperators

namespace SelmerRank.CubicPoint
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {P D : Type}
    (a : IntegralContent K) (S : Finset (FinitePrime K)) (c : ℕ)
    (Ω : (P × (Fin 10 → mixedSpace K)) × D → Prop) (u : CubicBodyLabels K c → ℝ)
    (t : CubicBodyLabels K c → P) (q : CubicAdelicClass K)

def cubicBodyCylinderMain (Y : ℝ) : ℝ :=
  ∑ I ∈ (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset, ∑ᶠ z : CubicRecordCylinders S I c,
    cubicRecordCoefficient a S I c u z *
      (volume.real (cubicRecordWindow Ω (cubicRecordParameter S I c t z)) /
        ZLattice.covolume (cubicCoefficientLattice q)) *
      (vectorLaw K 10).real (bodyRecordSet S c I z)

theorem cubicBodyTruncated_error (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hc : 6 ≤ c) (Y : ℝ) (A : Finset (CubicBodyPoint q))
    (hd : ∀ x ∈ A, ternaryCubicDiscriminant x.val.coordinates ≠ 0)
    (hA : ∀ x : CubicBodyPoint q, ∀ l : CubicBodyLabels K c, ∀ d, Ω ((t l,cubicMixedCoeffs x.val),d) → x ∈ A) :
    (∑ x ∈ A, cubicBodyTruncated a S c Ω u t q Y x) - cubicBodyCylinderMain a S c Ω u t q Y =
      ∑ I ∈ (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset, ∑ᶠ z : CubicRecordCylinders S I c,
        cubicRecordCoefficient a S I c u z *
          ((Nat.card (cubicResidueArchPointSet q (CubicRecordPlaces S I) (cubicRecordOrders S I c) z.2
            (cubicRecordWindow Ω (cubicRecordParameter S I c t z))) : ℝ) -
          (volume.real (cubicRecordWindow Ω (cubicRecordParameter S I c t z)) /
            ZLattice.covolume (cubicCoefficientLattice q)) *
          (twistedVectorLaw (cubicNormalizedVectorChange q)).real
            (twistedResidue (cubicNormalizedVectorChange q) (CubicRecordPlaces S I)
              (cubicRecordOrders S I c) ⁻¹' {z.2})) := by
  rw [cubicBodyTruncated_sum a S c Ω u t q hInv hc Y A hd hA,cubicBodyCylinderMain,
    ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro I _
  let : Fintype (CubicRecordCylinders S I c) := @Fintype.ofFinite _ (cubicRecordCylinders_finite S I c)
  rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [bodyRecordSet_mass S c q I z,mul_sub,mul_assoc]

variable [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]

/-- Uniform in the finite labels, weights and precision of the individual
residue cylinders. The archimedean family must realize the indicated windows. -/
theorem cubicBodyTruncated_discrepancy (hBW : BarroeroWidmerProjectionInput)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hc : 6 ≤ c) (R δ : ℝ) (hR : 1 ≤ R) (hδ : 0 < δ)
    (hsmall : δ*(2*c*10+3:ℕ) < cubicLatticeSaving K/2)
    (F : (P × (Fin 10 → mixedSpace K)) × D → Prop) (hF : RealExpRegion _ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z ρ : ℝ), 1 ≤ Z → 0 ≤ ρ → 10*ρ ≤ cubicLatticeSaving K →
      ∀ (u : CubicBodyLabels K c → ℝ)
        (t : CubicBodyLabels K c → P) (A : Finset (CubicBodyPoint q)),
      (∀ l, |u l| ≤ 1) →
      (∀ x ∈ A, ternaryCubicDiscriminant x.val.coordinates ≠ 0) →
      (∀ x : CubicBodyPoint q, ∀ l, ∀ d, F ((t l,cubicMixedCoeffs x.val),d) → x ∈ A) →
      (∀ l y, (∃ d, F ((t l,y),d)) → ∀ i, ‖y i‖ ≤ R * Z^(cubicBoxExponent K ρ)) →
      |(∑ x ∈ A, cubicBodyTruncated a S c F u t q (Z^δ) x) -
        cubicBodyCylinderMain a S c F u t q (Z^δ)| ≤ C * Z^(5/6-cubicLatticeSaving K/2) := by
  obtain ⟨B,hB,hb⟩ := cubicResidueArchPointSet_discrepancy hBW q R hR F hF
  obtain ⟨C,hC,hs⟩ := cubicRecordCylinders_saving S c δ hδ hsmall
  refine ⟨C*B,mul_nonneg hC hB,?_⟩
  intro Z ρ hZ hρ hρ' u t A hu hd hA hbox
  rw [cubicBodyTruncated_error a S c F u t q hInv hc _ A hd hA]
  apply hs Z B hZ hB _ (fun _ h => (Set.Finite.mem_toFinset _).mp h)
  intro I _ z
  rw [abs_mul]
  exact (mul_le_mul (cubicRecordCoefficient_abs a S I c u hu z)
    (hb _ _ z.2 _ Z ρ hZ hρ hρ' (hbox (cubicBodyLabels c (cubicRecordLift S I c z.2) (S ∪ z.1.val)))) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end SelmerRank.CubicPoint
