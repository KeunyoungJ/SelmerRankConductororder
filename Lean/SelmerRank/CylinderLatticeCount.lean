import SelmerRank.CylinderData
import SelmerRank.ArchSignedVolume

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set
open NumberField.Units.dirichletUnitTheorem
open scoped NumberField Classical nonZeroDivisors Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem cylinderTuple_difference {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (a : IntegralContent K) (p q : CoefficientPair a) :
    coefficientResidueTuple a S C.precision p =
      coefficientResidueTuple a S C.precision q ↔
      coefficientArch p-coefficientArch q ∈ pairIntegralLattice a (cylinderModulus C) := by
  rw [coefficientResidueTuple_eq_iff,pairIntegralLattice_mem]
  have he (k : ℕ) : coefficientIdeal a k *
      (idealOfOrders (fun v => if hv : v ∈ S then C.precision ⟨v,hv⟩ else 0):NFFractionalIdeal K) =
      ((a^k*cylinderModulus C).val:NFFractionalIdeal K) := by
    unfold coefficientIdeal cylinderModulus integralIdealOfOrders cylinderOrder
    rw [Submonoid.coe_mul,SubmonoidClass.coe_pow,FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_pow]
  rw [he,he]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨⟨p.1.val-q.1.val,h1,map_sub _ _ _⟩,p.2.val-q.2.val,h2,map_sub _ _ _⟩
  · rintro ⟨⟨u,hu,he⟩,v,hv,hf⟩
    change mixedEmbedding K u = mixedEmbedding K p.1.val-mixedEmbedding K q.1.val at he
    change mixedEmbedding K v = mixedEmbedding K p.2.val-mixedEmbedding K q.2.val at hf
    rw [← map_sub] at he hf
    rw [← mixedEmbedding_injective K he,← mixedEmbedding_injective K hf]
    exact ⟨hu,hv⟩

def cylinderLatticeSet {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (a : IntegralContent K) (r : CylinderTuple C) (Z W : ℝ) (s : RealPlaces K → Bool) : Set (CoefficientPair a) :=
  {p | coefficientResidueTuple a S C.precision p = r ∧
    coefficientArch p ∈ archSignedCut Z W s}

theorem cylinderLatticeSet_card {S : Finset (FinitePrime K)} (C : LocalCylinderData S)
    (a : IntegralContent K) (r : CylinderTuple C) (Z W : ℝ) (s : RealPlaces K → Bool) :
    ∃ t : ArchPair K,
      Nat.card (cylinderLatticeSet C a r Z W s) =
        Nat.card {x : ArchCoordIndex K → ℝ // x ∈ coordinateLattice a (cylinderModulus C) ∧
          archSignedFamily s ((Z,W,t),x)} := by
  obtain ⟨q,hq⟩ := coefficientResidueTuple_surjective a S C.precision r
  let t := coefficientArch q
  refine ⟨t,?_⟩
  let f : cylinderLatticeSet C a r Z W s →
      {x : ArchCoordIndex K → ℝ // x ∈ coordinateLattice a (cylinderModulus C) ∧
        archSignedFamily s ((Z,W,t),x)} := fun p =>
    ⟨archCoordinates K (coefficientArch p.val-t),by
      have hp := p.property
      constructor
      · change (archCoordinates K).symm (archCoordinates K (coefficientArch p.val-t)) ∈ pairIntegralLattice a (cylinderModulus C)
        rw [(archCoordinates K).symm_apply_apply]
        exact (cylinderTuple_difference C a p.val q).mp (hp.1.trans hq.symm)
      · change (archCoordinates K).symm (archCoordinates K (coefficientArch p.val-t))+t ∈ archSignedCut Z W s
        rw [(archCoordinates K).symm_apply_apply,sub_add_cancel]
        exact hp.2⟩
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro p p' he
    apply Subtype.ext
    apply coefficientArch_injective a
    exact sub_left_injective ((archCoordinates K).injective (congrArg Subtype.val he))
  · intro x
    have hx : (archCoordinates K).symm x.val ∈ pairIntegralLattice a (cylinderModulus C) := x.property.1
    obtain ⟨p,hp⟩ := coefficientArch_lattice_lift a _ q _ hx
    have hres := (cylinderTuple_difference C a p q).mpr (by rw [hp,add_sub_cancel_right]; exact hx)
    have harch : coefficientArch p ∈ archSignedCut Z W s := by
      rw [hp]
      exact x.property.2
    refine ⟨⟨p,hres.trans hq,harch⟩,Subtype.ext ?_⟩
    change archCoordinates K (coefficientArch p-t) = x.val
    rw [hp,add_sub_cancel_right,(archCoordinates K).apply_symm_apply]

theorem archSignedFamily_volume (Z W : ℝ) (t : ArchPair K) (s : RealPlaces K → Bool) :
    volume.real {x | archSignedFamily s ((Z,W,t),x)} =
      volume.real (archSignedCut (K := K) Z W s) := by
  let hB : BorelSpace (mixedSpace K) := inferInstance
  let hB' : BorelSpace (ArchPair K) := inferInstance
  let hhaar : Measure.IsAddHaarMeasure (volume : Measure (ArchPair K)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hm : MeasurableSet (archSignedCut (K := K) Z W s) :=
    archSignedCut_measurable Z W s
  have hmp : MeasurePreserving ((archCoordinates K).toHomeomorph.toMeasurableEquiv) :=
    archCoordinates_measurePreserving
  change volume.real ((archCoordinates K).symm ⁻¹' ((fun p : ArchPair K => p+t) ⁻¹' archSignedCut Z W s)) = _
  have ht : MeasurableSet ((fun p : ArchPair K => p+t) ⁻¹' archSignedCut Z W s) :=
    hm.preimage (continuous_id.add continuous_const).measurable
  have he := hmp.symm.measureReal_preimage ht.nullMeasurableSet
  change volume.real ((archCoordinates K).symm ⁻¹' ((fun p : ArchPair K => p+t) ⁻¹' archSignedCut Z W s)) = _ at he
  rw [he,Measure.real_def,measure_preimage_add_right]
  rfl

end SelmerRank
