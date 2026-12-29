import SelmerRank.InfiniteCompletionPrimitive

set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical

namespace SelmerRank
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (σ : K ≃+* L) (w : InfinitePlace L)

def transportedInfinitePlace : InfinitePlace K :=
  w.comap σ.toRingHom

local notation "v₀" => transportedInfinitePlace σ w

def transportedWithAbsMap : WithAbs (v₀).1 →+* WithAbs w.1 :=
  (WithAbs.equiv w.1).symm.toRingHom.comp (σ.toRingHom.comp (WithAbs.equiv (v₀).1).toRingHom)

omit [NumberField K] [NumberField L] in
theorem transportedWithAbsMap_isometry : Isometry (transportedWithAbsMap σ w) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  rw [WithAbs.norm_eq_apply_ofAbs,WithAbs.norm_eq_apply_ofAbs]
  change w (σ x.ofAbs) = (v₀) x.ofAbs
  rfl

/-- Transport of actual archimedean completions under a field
isomorphism, respecting the pulled-back infinite place. -/
def infiniteCompletionTransport : (v₀).Completion →+* w.Completion :=
  (InfinitePlace.Completion.equiv w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom (transportedWithAbsMap σ w)
      (transportedWithAbsMap_isometry σ w).continuous).comp
      (InfinitePlace.Completion.equiv v₀).toRingHom)

omit [NumberField K] [NumberField L] in
theorem infiniteCompletionTransport_algebraMap (x : K) :
    infiniteCompletionTransport σ w (algebraMap K (v₀).Completion x) =
      algebraMap L w.Completion (σ x) := by
  apply InfinitePlace.Completion.ext
  change UniformSpace.Completion.mapRingHom (transportedWithAbsMap σ w)
    (transportedWithAbsMap_isometry σ w).continuous
    (UniformSpace.Completion.coeRingHom ((WithAbs.equiv (v₀).1).symm x)) = _
  exact UniformSpace.Completion.mapRingHom_coe (transportedWithAbsMap_isometry σ w).continuous
    ((WithAbs.equiv (v₀).1).symm x)


omit [NumberField K] [NumberField L] in
theorem transportedWithAbsMap_surjective : Function.Surjective (transportedWithAbsMap σ w) :=
  (WithAbs.equiv w.1).symm.surjective.comp (σ.surjective.comp (WithAbs.equiv (v₀).1).surjective)

def transportedWithAbsIsometryEquiv : WithAbs (v₀).1 ≃ᵢ WithAbs w.1 where
  toEquiv := Equiv.ofBijective _ ⟨(transportedWithAbsMap_isometry σ w).injective,
    transportedWithAbsMap_surjective σ w⟩
  isometry_toFun := transportedWithAbsMap_isometry σ w

def transportedWithAbsUniformEquiv : WithAbs (v₀).1 ≃ᵤ WithAbs w.1 where
  toEquiv := (transportedWithAbsIsometryEquiv σ w).toEquiv
  uniformContinuous_toFun := (transportedWithAbsIsometryEquiv σ w).isometry.uniformContinuous
  uniformContinuous_invFun := (transportedWithAbsIsometryEquiv σ w).symm.isometry.uniformContinuous

omit [NumberField K] [NumberField L] in
theorem infiniteCompletionTransport_surjective : Function.Surjective (infiniteCompletionTransport σ w) :=
  (InfinitePlace.Completion.equiv w).symm.surjective.comp
    ((UniformSpace.Completion.mapEquiv (transportedWithAbsUniformEquiv σ w)).surjective.comp
      (InfinitePlace.Completion.equiv v₀).surjective)

def infiniteCompletionTransportEquiv : (v₀).Completion ≃+* w.Completion :=
  RingEquiv.ofBijective (infiniteCompletionTransport σ w)
    ⟨(infiniteCompletionTransport σ w).injective,infiniteCompletionTransport_surjective σ w⟩

omit [NumberField K] [NumberField L] in
theorem infiniteCompletionTransportEquiv_algebraMap (x : K) :
    infiniteCompletionTransportEquiv σ w (algebraMap K (v₀).Completion x) =
      algebraMap L w.Completion (σ x) :=
  infiniteCompletionTransport_algebraMap σ w x

end SelmerRank
