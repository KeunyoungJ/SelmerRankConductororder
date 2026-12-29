import SelmerRank.ArchDefinability
import SelmerRank.IdealCovolume

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Module Set
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev ArchCoordIndex (K : Type) [Field K] [NumberField K] := index K ⊕ index K

def archStdBasis (K : Type) [Field K] [NumberField K] :
    Basis (ArchCoordIndex K) ℝ (ArchPair K) := (stdBasis K).prod (stdBasis K)

def archCoordinates (K : Type) [Field K] [NumberField K] :
    ArchPair K ≃L[ℝ] (ArchCoordIndex K → ℝ) := (archStdBasis K).equivFunL

theorem archStdBasis_volume : volume (ZSpan.fundamentalDomain (archStdBasis K)) = 1 := by
  have he : ZSpan.fundamentalDomain (archStdBasis K) =
      ZSpan.fundamentalDomain (stdBasis K) ×ˢ ZSpan.fundamentalDomain (stdBasis K) := by
    ext p
    rw [mem_prod,ZSpan.mem_fundamentalDomain,ZSpan.mem_fundamentalDomain,ZSpan.mem_fundamentalDomain]
    simp only [archStdBasis,Sum.forall,Basis.prod_repr_inl,Basis.prod_repr_inr]
  rw [he]
  change ((volume : Measure (mixedSpace K)).prod volume)
      (ZSpan.fundamentalDomain (stdBasis K) ×ˢ ZSpan.fundamentalDomain (stdBasis K)) = 1
  rw [Measure.prod_prod,volume_fundamentalDomain_stdBasis,one_mul]

theorem archCoordinates_measurePreserving :
    MeasurePreserving (archCoordinates K) volume volume := by
  let hB : BorelSpace (mixedSpace K) := inferInstance
  let hB' : BorelSpace (ArchPair K) := inferInstance
  let hhaar : Measure.IsAddHaarMeasure (volume : Measure (ArchPair K)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  refine ⟨(archCoordinates K).continuous.measurable,?_⟩
  have he : (archStdBasis K).addHaar = (volume : Measure (ArchPair K)) := by
    rw [Basis.addHaar_eq_iff,Basis.coe_parallelepiped,
      ← measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped (archStdBasis K) volume),archStdBasis_volume]
  rw [← he,Basis.map_addHaar]
  have hb : (archStdBasis K).map (archCoordinates K).toLinearEquiv = Pi.basisFun ℝ (ArchCoordIndex K) := by
    ext i j
    simp [archCoordinates,Basis.equivFunL,Pi.single_apply,eq_comm]
  rw [hb,Basis.addHaar_eq_iff,Basis.coe_parallelepiped,
    ← measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped (Pi.basisFun ℝ (ArchCoordIndex K)) volume),
    ZSpan.fundamentalDomain_pi_basisFun,volume_pi,Measure.pi_pi]
  simp [Real.volume_Ico]

theorem archCoordinates_index_card : Fintype.card (index K) = Module.finrank ℚ K := by
  rw [← Module.finrank_eq_card_basis (stdBasis K),mixedEmbedding.finrank]

theorem archCoordinates_left_bound (p : ArchPair K) (i : index K) :
    |archCoordinates K p (Sum.inl i)| ≤ ‖p.1‖ := by
  change |(stdBasis K).repr p.1 i| ≤ ‖p.1‖
  rcases i with v|⟨v,j⟩
  · rw [stdBasis_apply_isReal]
    exact (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ _ :
      |p.1.1 v| ≤ ‖p.1.1‖).trans (le_max_left _ _)
  · fin_cases j
    · change |(stdBasis K).repr p.1 (Sum.inr (v,0))| ≤ _
      rw [stdBasis_apply_isComplex_fst]
      exact (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ _).trans (le_max_right _ _))
    · change |(stdBasis K).repr p.1 (Sum.inr (v,1))| ≤ _
      rw [stdBasis_apply_isComplex_snd]
      exact (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm _ _).trans (le_max_right _ _))

theorem archCoordinates_right_bound (p : ArchPair K) (i : index K) :
    |archCoordinates K p (Sum.inr i)| ≤ ‖p.2‖ := by
  change |(stdBasis K).repr p.2 i| ≤ ‖p.2‖
  exact archCoordinates_left_bound (p.2,p.1) i

def coordinateLattice (a m : IntegralContent K) : Submodule ℤ (ArchCoordIndex K → ℝ) :=
  ZLattice.comap ℝ (pairIntegralLattice a m) (archCoordinates K).symm.toLinearMap

theorem coordinateLattice_covolume (a m : IntegralContent K) :
    ZLattice.covolume (coordinateLattice a m) =
      (excessNorm a)^10*(excessNorm m)^2*(ZLattice.covolume (mixedEmbedding.integerLattice K))^2 := by
  let hB : BorelSpace (mixedSpace K) := inferInstance
  let hB' : BorelSpace (ArchPair K) := inferInstance
  let hhaar : Measure.IsAddHaarMeasure (volume : Measure (ArchPair K)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hmp : MeasurePreserving ((archCoordinates K).toHomeomorph.toMeasurableEquiv) :=
    archCoordinates_measurePreserving
  rw [coordinateLattice,ZLattice.covolume_comap _ _ _ hmp.symm,pairIntegralLattice_covolume]

end SelmerRank
