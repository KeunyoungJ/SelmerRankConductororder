import SelmerRank.AtlasEvaluation

set_option autoImplicit false
noncomputable section
open scoped Classical NumberField

namespace SelmerRank

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {R : Type} [CommRing R] [Algebra ℚ R]

def evaluationImage (f : R →+* F) : IntermediateField ℚ F :=
  Algebra.IsAlgebraic.toIntermediateField f.toRatAlgHom.range

def evaluationImageHom (f : R →+* F) : R →ₐ[ℚ] evaluationImage f :=
  f.toRatAlgHom.rangeRestrict

theorem evaluationImageHom_surjective (f : R →+* F) :
    Function.Surjective (evaluationImageHom f) :=
  f.toRatAlgHom.rangeRestrict_surjective

theorem evaluationImageHom_ker (f : R →+* F) :
    RingHom.ker (evaluationImageHom f).toRingHom = RingHom.ker f := by
  ext x
  change evaluationImageHom f x = 0 ↔ f x = 0
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

def evaluationImageIso (f : R →+* F) (g : R →+* K) (h : RingHom.ker f = RingHom.ker g) :
    evaluationImage f ≃ₐ[ℚ] evaluationImage g :=
  (Ideal.quotientKerAlgEquivOfSurjective (evaluationImageHom_surjective f)).symm.trans
    ((Ideal.quotientEquivAlgOfEq ℚ ((evaluationImageHom_ker f).trans (h.trans (evaluationImageHom_ker g).symm))).trans
      (Ideal.quotientKerAlgEquivOfSurjective (evaluationImageHom_surjective g)))

theorem evaluationImageIso_apply (f : R →+* F) (g : R →+* K) (h : RingHom.ker f = RingHom.ker g) (x : R) :
    evaluationImageIso f g h (evaluationImageHom f x) = evaluationImageHom g x := by
  unfold evaluationImageIso
  erw [AlgEquiv.trans_apply,Ideal.quotientKerAlgEquivOfSurjective_symm_apply]
  rfl

variable {I : Type} [Finite I]

theorem logHeight_ringEquiv (e : F ≃+* K) (x : I → F) :
    Height.logHeight (fun i => e (x i)) = Height.logHeight x := by
  let : Algebra F K := e.toRingHom.toAlgebra
  have he : Module.finrank F K = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr e.bijective
  change Height.logHeight (extendVector x : I → K) = _
  rw [logHeight_extension,he,Nat.cast_one,one_mul]

theorem evaluationHeight_normalized (f : R →+* F) (x : I → R) :
    Height.logHeight (fun i => f (x i)) / Module.finrank ℚ F =
      Height.logHeight (fun i => evaluationImageHom f (x i)) / Module.finrank ℚ (evaluationImage f) := by
  let E := evaluationImage f
  let y : I → E := fun i => evaluationImageHom f (x i)
  change Height.logHeight (extendVector y : I → F) / Module.finrank ℚ F =
    Height.logHeight y / Module.finrank ℚ E
  rw [logHeight_extension,← Module.finrank_mul_finrank ℚ E F,Nat.cast_mul]
  have hE : (Module.finrank E F:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hn : (Module.finrank ℚ E:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp

theorem evaluationHeight_ker (f : R →+* F) (g : R →+* K) (h : RingHom.ker f = RingHom.ker g)
    (x : I → R) :
    Height.logHeight (fun i => f (x i)) / Module.finrank ℚ F =
      Height.logHeight (fun i => g (x i)) / Module.finrank ℚ K := by
  let e := evaluationImageIso f g h
  rw [evaluationHeight_normalized,evaluationHeight_normalized]
  have he := logHeight_ringEquiv e.toRingEquiv (fun i => evaluationImageHom f (x i))
  simp only [AlgEquiv.coe_toRingEquiv,evaluationImageIso_apply,e] at he
  rw [he,e.toLinearEquiv.finrank_eq]

end SelmerRank
