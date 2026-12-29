import SelmerRank.RawPairRegion
import Mathlib.Algebra.Module.ZLattice.Covolume

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Module Module.Free Set
open scoped NumberField Classical nonZeroDivisors ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem idealLattice_covolume (I : (NFFractionalIdeal K)ˣ) :
    ZLattice.covolume (idealLattice K I) =
      (FractionalIdeal.absNorm I.val : ℝ)*ZLattice.covolume (mixedEmbedding.integerLattice K) := by
  let e : ChooseBasisIndex ℤ (𝓞 K) ≃ ChooseBasisIndex ℤ I :=
    Fintype.equivOfCardEq (by rw [← finrank_eq_card_chooseBasisIndex,← finrank_eq_card_chooseBasisIndex,
      fractionalIdeal_rank])
  let b := (fractionalIdealLatticeBasis K I).reindex e.symm
  have he : ZSpan.fundamentalDomain b = ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K I) := by
    ext x
    simp only [ZSpan.mem_fundamentalDomain,b,Basis.repr_reindex]
    exact e.forall_congr' (fun _ => by simp)
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K I),
    ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_integerLattice K),
    ← he,ZSpan.measureReal_fundamentalDomain b volume (latticeBasis K)]
  congr 1
  have h := det_basisOfFractionalIdeal_eq_norm K I e
  have h1 : (b : ChooseBasisIndex ℤ (𝓞 K) → mixedSpace K) =
      mixedEmbedding K ∘ basisOfFractionalIdeal K I ∘ e := by
    funext i
    simp [b]
  rwa [h1]

theorem integerLattice_covolume_pos : 0 < ZLattice.covolume (mixedEmbedding.integerLattice K) :=
  ZLattice.covolume_pos _ _

def integralLattice (a : IntegralContent K) : Submodule ℤ (mixedSpace K) :=
  idealLattice K (FractionalIdeal.mk0 K a)

theorem integralLattice_covolume (a : IntegralContent K) :
    ZLattice.covolume (integralLattice a) =
      excessNorm a * ZLattice.covolume (mixedEmbedding.integerLattice K) := by
  unfold integralLattice excessNorm
  rw [idealLattice_covolume,FractionalIdeal.coe_mk0,FractionalIdeal.coeIdeal_absNorm,Rat.cast_natCast]

theorem integralLattice_mem (a : IntegralContent K) (x : mixedSpace K) :
    x ∈ integralLattice a ↔ ∃ y : K, y ∈ (a.val:NFFractionalIdeal K) ∧ mixedEmbedding K y = x :=
  mem_idealLattice K (FractionalIdeal.mk0 K a)

def pairIntegralLattice (a m : IntegralContent K) : Submodule ℤ (ArchPair K) :=
  (integralLattice (a^4*m)).prod (integralLattice (a^6*m))

theorem pairIntegralLattice_mem (a m : IntegralContent K) (p : ArchPair K) :
    p ∈ pairIntegralLattice a m ↔
      (∃ x : K, x ∈ ((a^4*m).val:NFFractionalIdeal K) ∧ mixedEmbedding K x = p.1) ∧
      (∃ y : K, y ∈ ((a^6*m).val:NFFractionalIdeal K) ∧ mixedEmbedding K y = p.2) := by
  rw [pairIntegralLattice,Submodule.mem_prod,integralLattice_mem,integralLattice_mem]

def pairIntegralBasis (a m : IntegralContent K) :
    Basis (ChooseBasisIndex ℤ (FractionalIdeal.mk0 K (a^4*m)) ⊕
      ChooseBasisIndex ℤ (FractionalIdeal.mk0 K (a^6*m))) ℝ (ArchPair K) :=
  (fractionalIdealLatticeBasis K (FractionalIdeal.mk0 K (a^4*m))).prod
    (fractionalIdealLatticeBasis K (FractionalIdeal.mk0 K (a^6*m)))

theorem pairIntegralBasis_span (a m : IntegralContent K) :
    Submodule.span ℤ (range (pairIntegralBasis a m)) = pairIntegralLattice a m := by
  ext p
  rw [pairIntegralLattice,Submodule.mem_prod,integralLattice,integralLattice,← span_idealLatticeBasis,
    ← span_idealLatticeBasis,Basis.mem_span_iff_repr_mem,Basis.mem_span_iff_repr_mem,Basis.mem_span_iff_repr_mem]
  simp only [pairIntegralBasis,Sum.forall,Basis.prod_repr_inl,Basis.prod_repr_inr]

instance (a m : IntegralContent K) : DiscreteTopology (pairIntegralLattice a m) := by
  rw [← pairIntegralBasis_span]
  infer_instance

instance (a m : IntegralContent K) : IsZLattice ℝ (pairIntegralLattice a m) := by
  constructor
  rw [← pairIntegralBasis_span]
  exact ZSpan.span_top _

theorem pairIntegralBasis_domain (a m : IntegralContent K) :
    ZSpan.fundamentalDomain (pairIntegralBasis a m) =
      ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K (FractionalIdeal.mk0 K (a^4*m))) ×ˢ
      ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K (FractionalIdeal.mk0 K (a^6*m))) := by
  ext p
  rw [mem_prod,ZSpan.mem_fundamentalDomain,ZSpan.mem_fundamentalDomain,ZSpan.mem_fundamentalDomain]
  simp only [pairIntegralBasis,Sum.forall,Basis.prod_repr_inl,Basis.prod_repr_inr]

theorem pairIntegralLattice_covolume (a m : IntegralContent K) :
    ZLattice.covolume (pairIntegralLattice a m) =
      (excessNorm a)^10*(excessNorm m)^2*(ZLattice.covolume (mixedEmbedding.integerLattice K))^2 := by
  let hB : BorelSpace (mixedSpace K) := inferInstance
  let hB' : BorelSpace (ArchPair K) := inferInstance
  let hhaar : Measure.IsAddHaarMeasure (volume : Measure (ArchPair K)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hfd : IsAddFundamentalDomain (pairIntegralLattice a m) (ZSpan.fundamentalDomain (pairIntegralBasis a m)) volume := by
    rw [← pairIntegralBasis_span]
    exact ZSpan.isAddFundamentalDomain _ _
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ hfd,pairIntegralBasis_domain]
  change (((volume : Measure (mixedSpace K)).prod volume)
    (ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K (FractionalIdeal.mk0 K (a^4*m))) ×ˢ
      ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K (FractionalIdeal.mk0 K (a^6*m))))).toReal = _
  rw [Measure.prod_prod,ENNReal.toReal_mul]
  change (volume.real (ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K (FractionalIdeal.mk0 K (a^4*m))))) *
    (volume.real (ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K (FractionalIdeal.mk0 K (a^6*m))))) = _
  rw [← ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K (FractionalIdeal.mk0 K (a^4*m))),
    ← ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K (FractionalIdeal.mk0 K (a^6*m)))]
  change ZLattice.covolume (integralLattice (a^4*m))*ZLattice.covolume (integralLattice (a^6*m)) = _
  rw [integralLattice_covolume,integralLattice_covolume]
  simp only [excessNorm,Submonoid.coe_mul,SubmonoidClass.coe_pow,map_mul,map_pow,Nat.cast_mul,Nat.cast_pow]
  ring

end SelmerRank
