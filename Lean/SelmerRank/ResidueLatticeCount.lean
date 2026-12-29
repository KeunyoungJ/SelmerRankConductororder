import SelmerRank.SieveResidueTuple
import SelmerRank.ArchLatticeFamily

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set
open NumberField.Units.dirichletUnitTheorem
open scoped NumberField Classical nonZeroDivisors Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def coefficientArch {a : IntegralContent K} (q : CoefficientPair a) : ArchPair K :=
  (mixedEmbedding K q.1.val,mixedEmbedding K q.2.val)

theorem coefficientArch_injective (a : IntegralContent K) :
    Function.Injective (@coefficientArch K _ _ a) := by
  intro p q h
  exact Prod.ext (Subtype.ext (mixedEmbedding_injective K (congrArg Prod.fst h)))
    (Subtype.ext (mixedEmbedding_injective K (congrArg Prod.snd h)))

theorem coefficientArch_pair (a : IntegralContent K) (p : Pair K)
    (h : contentIdeal p ≤ (a.val:NFFractionalIdeal K)) :
    coefficientArch (pairCoefficients a p h) = archPairOf p := rfl

theorem coefficientArch_pair_exists (a : IntegralContent K) (q : CoefficientPair a)
    (hq : archRegular (coefficientArch q)) :
    ∃ p : Pair K, p.val.1 ≠ 0 ∧ p.val.2 ≠ 0 ∧ contentIdeal p ≤ (a.val:NFFractionalIdeal K) ∧
      archPairOf p = coefficientArch q := by
  have h := hq w₀
  have ha : q.1.val ≠ 0 := fun hz => by simp [coefficientArch,hz] at h
  have hb : q.2.val ≠ 0 := fun hz => by simp [coefficientArch,hz] at h
  have hd : 4*q.1.val^3+27*q.2.val^2 ≠ 0 := by
    intro hz
    have hzero : archDiscriminant (coefficientArch q) = 0 := by
      unfold archDiscriminant coefficientArch
      change -16*(4*mixedEmbedding K q.1.val^3+27*mixedEmbedding K q.2.val^2) = 0
      rw [← map_pow,← map_pow,← map_ofNat (mixedEmbedding K) 4,← map_ofNat (mixedEmbedding K) 27,
        ← map_mul,← map_mul,← map_add,hz,map_zero,mul_zero]
    rw [hzero,map_zero] at h
    exact lt_irrefl _ h.2.2
  let p : Pair K := ⟨(q.1.val,q.2.val),hd⟩
  refine ⟨p,ha,hb,(pair_integral_iff_content p a).mp ?_,rfl⟩
  constructor
  · have h := q.1.property
    change q.1.val ∈ coefficientIdeal a 4 at h
    change q.1.val ∈ ((a.val^4:Ideal (𝓞 K)):NFFractionalIdeal K)
    simpa [coefficientIdeal,FractionalIdeal.coeIdeal_pow] using h
  · have h := q.2.property
    change q.2.val ∈ coefficientIdeal a 6 at h
    change q.2.val ∈ ((a.val^6:Ideal (𝓞 K)):NFFractionalIdeal K)
    simpa [coefficientIdeal,FractionalIdeal.coeIdeal_pow] using h

theorem sieveResidueTuple_difference (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (a : IntegralContent K) (i : LocalExponentList K)
    (p q : CoefficientPair a) :
    coefficientResidueTuple a i.1 (sieveResiduePrecision hC hS hP i) p =
      coefficientResidueTuple a i.1 (sieveResiduePrecision hC hS hP i) q ↔
      coefficientArch p-coefficientArch q ∈ pairIntegralLattice a (sieveModulus hC hS hP i) := by
  rw [coefficientResidueTuple_eq_iff,pairIntegralLattice_mem]
  have he (k : ℕ) : coefficientIdeal a k *
      (idealOfOrders (fun v => if hv : v ∈ i.1 then sieveResiduePrecision hC hS hP i ⟨v,hv⟩ else 0):NFFractionalIdeal K) =
      ((a^k*sieveModulus hC hS hP i).val:NFFractionalIdeal K) := by
    unfold coefficientIdeal sieveModulus integralIdealOfOrders
    rw [Submonoid.coe_mul,SubmonoidClass.coe_pow,FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_pow]
    rfl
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

theorem coefficientArch_lattice_lift (a m : IntegralContent K) (q : CoefficientPair a)
    (x : ArchPair K) (hx : x ∈ pairIntegralLattice a m) :
    ∃ p : CoefficientPair a, coefficientArch p = x+coefficientArch q := by
  obtain ⟨⟨u,hu,he⟩,v,hv,hf⟩ := (pairIntegralLattice_mem a m x).mp hx
  have hle (k : ℕ) : ((a^k*m).val:NFFractionalIdeal K) ≤ coefficientIdeal a k := by
    rw [coefficientIdeal,Submonoid.coe_mul,SubmonoidClass.coe_pow,FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_pow]
    exact mul_le_of_le_one_right' (FractionalIdeal.coeIdeal_le_one)
  let p : CoefficientPair a :=
    (⟨u+q.1.val,(coefficientIdeal a 4 : Submodule (𝓞 K) K).add_mem (hle 4 hu) q.1.property⟩,
     ⟨v+q.2.val,(coefficientIdeal a 6 : Submodule (𝓞 K) K).add_mem (hle 6 hv) q.2.property⟩)
  refine ⟨p,?_⟩
  exact Prod.ext (by change mixedEmbedding K (u+q.1.val) = _; rw [map_add,he]; rfl)
    (by change mixedEmbedding K (v+q.2.val) = _; rw [map_add,hf]; rfl)

def residueLatticeSet (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (a : IntegralContent K) (i : LocalExponentList K)
    (r : SieveResidueTuple hC hS hP i) (Z W : ℝ) : Set (CoefficientPair a) :=
  {p | coefficientResidueTuple a i.1 (sieveResiduePrecision hC hS hP i) p = r ∧
    coefficientArch p ∈ archConductorCut Z W}

theorem residueLatticeSet_card (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (a : IntegralContent K) (i : LocalExponentList K)
    (r : SieveResidueTuple hC hS hP i) (Z W : ℝ) :
    ∃ t : ArchPair K,
      Nat.card (residueLatticeSet hC hS hP a i r Z W) =
        Nat.card {x : ArchCoordIndex K → ℝ // x ∈ coordinateLattice a (sieveModulus hC hS hP i) ∧
          archLatticeFamily ((Z,W,t),x)} := by
  obtain ⟨q,hq⟩ := coefficientResidueTuple_surjective a i.1 (sieveResiduePrecision hC hS hP i) r
  let t := coefficientArch q
  refine ⟨t,?_⟩
  let f : residueLatticeSet hC hS hP a i r Z W →
      {x : ArchCoordIndex K → ℝ // x ∈ coordinateLattice a (sieveModulus hC hS hP i) ∧
        archLatticeFamily ((Z,W,t),x)} := fun p =>
    ⟨archCoordinates K (coefficientArch p.val-t),by
      have hp := p.property
      constructor
      · change (archCoordinates K).symm (archCoordinates K (coefficientArch p.val-t)) ∈ pairIntegralLattice a (sieveModulus hC hS hP i)
        rw [(archCoordinates K).symm_apply_apply]
        exact (sieveResidueTuple_difference hC hS hP a i p.val q).mp (hp.1.trans hq.symm)
      · change (archCoordinates K).symm (archCoordinates K (coefficientArch p.val-t))+t ∈ archConductorCut Z W
        rw [(archCoordinates K).symm_apply_apply,sub_add_cancel]
        exact hp.2⟩
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro p p' he
    apply Subtype.ext
    apply coefficientArch_injective a
    exact sub_left_injective ((archCoordinates K).injective (congrArg Subtype.val he))
  · intro x
    have hx : (archCoordinates K).symm x.val ∈ pairIntegralLattice a (sieveModulus hC hS hP i) := x.property.1
    obtain ⟨p,hp⟩ := coefficientArch_lattice_lift a _ q _ hx
    have hres := (sieveResidueTuple_difference hC hS hP a i p q).mpr (by rw [hp,add_sub_cancel_right]; exact hx)
    have harch : coefficientArch p ∈ archConductorCut Z W := by
      rw [hp]
      exact x.property.2
    refine ⟨⟨p,hres.trans hq,harch⟩,Subtype.ext ?_⟩
    change archCoordinates K (coefficientArch p-t) = x.val
    rw [hp,add_sub_cancel_right,(archCoordinates K).apply_symm_apply]

theorem archLatticeFamily_volume (Z W : ℝ) (t : ArchPair K) :
    volume.real {x | archLatticeFamily ((Z,W,t),x)} =
      volume.real (archConductorCut (K := K) Z W) := by
  let hB : BorelSpace (mixedSpace K) := inferInstance
  let hB' : BorelSpace (ArchPair K) := inferInstance
  let hhaar : Measure.IsAddHaarMeasure (volume : Measure (ArchPair K)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hm : MeasurableSet (archConductorCut (K := K) Z W) :=
    archDomain_measurable.inter ((measurableSet_lt archPairHeight_continuous.measurable measurable_const).inter
      (measurableSet_lt (archPairHeight_continuous.measurable.mul archRatio_measurable) measurable_const))
  have hmp : MeasurePreserving ((archCoordinates K).toHomeomorph.toMeasurableEquiv) :=
    archCoordinates_measurePreserving
  change volume.real ((archCoordinates K).symm ⁻¹' ((fun p : ArchPair K => p+t) ⁻¹' archConductorCut Z W)) = _
  have ht : MeasurableSet ((fun p : ArchPair K => p+t) ⁻¹' archConductorCut Z W) :=
    hm.preimage (continuous_id.add continuous_const).measurable
  have he := hmp.symm.measureReal_preimage ht.nullMeasurableSet
  change volume.real ((archCoordinates K).symm ⁻¹' ((fun p : ArchPair K => p+t) ⁻¹' archConductorCut Z W)) = _ at he
  rw [he,Measure.real_def,measure_preimage_add_right]
  rfl

end SelmerRank
