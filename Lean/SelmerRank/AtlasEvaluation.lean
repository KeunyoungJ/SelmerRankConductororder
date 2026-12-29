import SelmerRank.FieldHeightExtension

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical NumberField

namespace SelmerRank
open Conductor.Diagonal Conductor.Diagonal.Graph

variable {W : Scheme.{0}} {F K E : Type} [Field F] [Field K] [Field E] [Algebra E K]
variable {I : Type} {n : ℕ} (A : CartierAtlas W F I n)

/-- A lift to a specified chart whose range contains the support of the point. -/
def fieldAtlasLiftAt (P : fieldBase K ⟶ W) (i : I)
    (hi : P (IsLocalRing.closedPoint K) ∈ Set.range (A.incl i)) :
    FieldAtlasLift A P := by
  have : IsOpenImmersion (A.incl i) := A.immersion i
  have h : Set.range P ⊆ Set.range (A.incl i) := by
    rintro _ ⟨q,rfl⟩
    rwa [Subsingleton.elim q (IsLocalRing.closedPoint K)]
  let f := IsOpenImmersion.lift (A.incl i) P h
  exact ⟨i,(Spec.preimage f).hom,by
    change Spec.map (Spec.preimage f) ≫ _ = _
    rw [Spec.map_preimage]
    exact IsOpenImmersion.lift_fac _ _ _⟩

theorem fieldAtlasLiftAt_index (P : fieldBase K ⟶ W) (i : I) (hi) :
    (fieldAtlasLiftAt A P i hi).index = i := rfl

theorem fieldAtlasLift_support (P : fieldBase K ⟶ W) (p : FieldAtlasLift A P) :
    P (IsLocalRing.closedPoint K) ∈ Set.range (A.incl p.index) := by
  exact ⟨Spec.map (CommRingCat.ofHom p.eval) (IsLocalRing.closedPoint K),
    congrArg (fun f : fieldBase K ⟶ W => f (IsLocalRing.closedPoint K)) p.fac⟩

def fieldAtlasLiftExtend {x : fieldBase E ⟶ W} (p : FieldAtlasLift A x) :
    FieldAtlasLift A (Spec.map (CommRingCat.ofHom (algebraMap E K)) ≫ x) :=
  ⟨p.index,(algebraMap E K).comp p.eval,by
    change Spec.map (CommRingCat.ofHom p.eval ≫ CommRingCat.ofHom (algebraMap E K)) ≫ A.incl p.index = _
    rw [Spec.map_comp,Category.assoc,p.fac]⟩

theorem fieldSystemVector_extend {x : fieldBase E ⟶ W} {C : Type} (L : A.System C)
    (p : FieldAtlasLift A x) :
    fieldSystemVector L (fieldAtlasLiftExtend (K:=K) A p) =
      extendVector (fieldSystemVector L p) := rfl

variable [NumberField E] [NumberField K]

theorem fieldSystemHeight_extension {C : Type} [Finite C] (L : A.System C) (x : fieldBase E ⟶ W) :
    fieldSystemHeight L (Spec.map (CommRingCat.ofHom (algebraMap E K)) ≫ x) =
      (Module.finrank E K:ℝ)*fieldSystemHeight L x := by
  let p := fieldAtlasLift A x
  rw [fieldSystemHeight_eq L (fieldAtlasLiftExtend (K:=K) A p),fieldSystemVector_extend,
    logHeight_extension,fieldSystemHeight_eq L p]

theorem fieldDifferenceHeight_extension (L : A.Difference) (x : fieldBase E ⟶ W) :
    fieldDifferenceHeight L (Spec.map (CommRingCat.ofHom (algebraMap E K)) ≫ x) =
      (Module.finrank E K:ℝ)*fieldDifferenceHeight L x := by
  unfold fieldDifferenceHeight
  rw [fieldSystemHeight_extension,fieldSystemHeight_extension,mul_sub]

end SelmerRank
