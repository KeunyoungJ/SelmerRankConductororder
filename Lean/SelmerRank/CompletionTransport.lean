import SelmerRank.FinitePlaceTransport

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum MonoidWithZeroHom
open scoped Classical

namespace SelmerRank

section ValuedMap
variable {A B Γ : Type} [Field A] [Field B] [LinearOrderedCommGroupWithZero Γ]
    [Valued A Γ] [Valued B Γ]

set_option maxHeartbeats 1000000 in
/-- A surjective ring hom preserving the valuation is uniformly continuous. -/
theorem uniformContinuous_of_valued_preserving (f : A →+* B)
    (hf : Function.Surjective f) (hv : ∀ x, (Valued.v : Valuation B Γ) (f x) = Valued.v x) :
    UniformContinuous f := by
  apply uniformContinuous_of_continuousAt_zero
  rw [ContinuousAt,map_zero,(Valued.hasBasis_nhds_zero A Γ).tendsto_iff
    (Valued.hasBasis_nhds_zero B Γ)]
  intro γ _
  obtain ⟨y,hy⟩ := ValueGroup₀.restrict₀_surjective ((Valued.v : Valuation B Γ).toMonoidWithZeroHom) γ.val
  obtain ⟨x,rfl⟩ := hf y
  have hx : (Valued.v : Valuation A Γ).restrict x ≠ 0 := by
    rw [ne_eq,Valuation.restrict_eq_zero_iff,← hv]
    intro h
    exact γ.ne_zero (hy.symm.trans ((Valued.v : Valuation B Γ).restrict_eq_zero_iff.mpr h))
  refine ⟨Units.mk0 _ hx,trivial,?_⟩
  intro z hz
  change (Valued.v : Valuation A Γ).restrict z < _ at hz
  change (Valued.v : Valuation B Γ).restrict (f z) < _
  rw [← hy]
  change (Valued.v : Valuation B Γ).restrict (f z) < (Valued.v : Valuation B Γ).restrict (f x)
  rw [Valuation.restrict_lt_iff,hv,hv]
  change (Valued.v : Valuation A Γ).restrict z < (Valued.v : Valuation A Γ).restrict x at hz
  exact (Valuation.restrict_lt_iff _).mp hz

end ValuedMap

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (σ : K ≃+* L) (w : FinitePrime L)
local notation "v" => transportedFinitePrime σ w

theorem transportedFinitePrime_uniformContinuous :
    UniformContinuous (WithVal.map ((v).valuation K) (w.valuation L) σ.toRingHom) := by
  apply uniformContinuous_of_valued_preserving
  · exact (WithVal.congr ((v).valuation K) (w.valuation L) σ).surjective
  · intro x
    exact (transportedFinitePrime_valuation σ w x.ofVal).symm

/-- A field isomorphism transports the completion at the comapped
prime to the completion at the given prime. -/
def finiteCompletionTransport : (v).adicCompletion K →+* w.adicCompletion L :=
  (adicCompletion.equiv L w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom (WithVal.map ((v).valuation K) (w.valuation L) σ.toRingHom)
      (transportedFinitePrime_uniformContinuous σ w).continuous).comp
      (adicCompletion.equiv K v).toRingHom)

theorem finiteCompletionTransport_algebraMap (x : K) :
    finiteCompletionTransport σ w (algebraMap K ((v).adicCompletion K) x) =
      algebraMap L (w.adicCompletion L) (σ x) := by
  change (adicCompletion.equiv L w).symm
    (UniformSpace.Completion.mapRingHom (WithVal.map ((v).valuation K) (w.valuation L) σ.toRingHom)
      (transportedFinitePrime_uniformContinuous σ w).continuous
      (UniformSpace.Completion.coeRingHom ((WithVal.equiv ((v).valuation K)).symm x))) = _
  exact congrArg (fun y => (adicCompletion.equiv L w).symm y)
    (UniformSpace.Completion.mapRingHom_coe (transportedFinitePrime_uniformContinuous σ w).continuous
      ((WithVal.equiv ((v).valuation K)).symm x))


def transportedWithValUniformEquiv :
    WithVal ((v).valuation K) ≃ᵤ WithVal (w.valuation L) where
  toEquiv := (WithVal.congr ((v).valuation K) (w.valuation L) σ).toEquiv
  uniformContinuous_toFun := transportedFinitePrime_uniformContinuous σ w
  uniformContinuous_invFun := by
    change UniformContinuous (WithVal.map (w.valuation L) ((v).valuation K) σ.symm.toRingHom)
    apply uniformContinuous_of_valued_preserving
    · exact (WithVal.congr (w.valuation L) ((v).valuation K) σ.symm).surjective
    · intro y
      change (v).valuation K (σ.symm y.ofVal) = w.valuation L y.ofVal
      rw [transportedFinitePrime_valuation,σ.apply_symm_apply]

theorem finiteCompletionTransport_surjective : Function.Surjective (finiteCompletionTransport σ w) :=
  (adicCompletion.equiv L w).symm.surjective.comp
    ((UniformSpace.Completion.mapEquiv (transportedWithValUniformEquiv σ w)).surjective.comp
      (adicCompletion.equiv K v).surjective)

def finiteCompletionTransportEquiv : (v).adicCompletion K ≃+* w.adicCompletion L :=
  RingEquiv.ofBijective (finiteCompletionTransport σ w)
    ⟨(finiteCompletionTransport σ w).injective,finiteCompletionTransport_surjective σ w⟩

theorem finiteCompletionTransportEquiv_algebraMap (x : K) :
    finiteCompletionTransportEquiv σ w (algebraMap K ((v).adicCompletion K) x) =
      algebraMap L (w.adicCompletion L) (σ x) :=
  finiteCompletionTransport_algebraMap σ w x

end SelmerRank
