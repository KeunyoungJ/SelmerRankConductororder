import SelmerRank.HigherProjectiveChart
import SelmerRank.HigherAtlasFrames
import SelmerRank.HigherProjectivePoint
import Conductor.GraphIntegralCharts

/-! Comparison of projective height coordinates over the integral and rational
projective spaces for arbitrary finite systems of sections. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph Parametrization
attribute [local instance] MvPolynomial.gradedAlgebra
variable {C : Type}

def projectiveIntegerMap (C : Type) :
    Proj (homogeneousSubmodule C ℚ) ⟶ Proj (homogeneousSubmodule C ℤ) :=
  Proj.map (coeffGraded (Int.castRingHom ℚ)) (coeffGraded_irrelevant _)

theorem projective_integer_chart (k : C) :
    Proj.awayι _ (X k) (pivot_mem k) Nat.zero_lt_one ≫ projectiveIntegerMap C =
      Spec.map (CommRingCat.ofHom (chartCoefficientMap k)) ≫
        Proj.awayι _ (X k) (int_pivot_mem k) Nat.zero_lt_one := by
  have h := Proj.awayι_comp_map (coeffGraded (ι := C) (Int.castRingHom ℚ))
    (coeffGraded_irrelevant _) Nat.zero_lt_one (X k) (int_pivot_mem k)
  have he (f : MvPolynomial C ℚ) (hf : f ∈ homogeneousSubmodule C ℚ 1)
      (hM : Submonoid.powers (X k : MvPolynomial C ℤ) ≤
        (Submonoid.powers f).comap (coeffGraded (Int.castRingHom ℚ))) (e : f = X k) :
      (Proj.awayι _ f hf Nat.zero_lt_one ≫ projectiveIntegerMap C =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map
          (coeffGraded (Int.castRingHom ℚ)) hM)) ≫
          Proj.awayι _ (X k) (int_pivot_mem k) Nat.zero_lt_one) →
      Proj.awayι _ (X k) (pivot_mem k) Nat.zero_lt_one ≫ projectiveIntegerMap C =
        Spec.map (CommRingCat.ofHom (chartCoefficientMap k)) ≫
          Proj.awayι _ (X k) (int_pivot_mem k) Nat.zero_lt_one := by
    subst f
    exact id
  exact he _ _ _ (map_X (Int.castRingHom ℚ) k) h

def integerCoordinate (k j : C) : IntDegreeZero k :=
  Away.mk _ (int_pivot_mem k) 1 (X j) (by simpa using int_pivot_mem j)

theorem projective_integer_coordinate (k j : C) :
    chartCoefficientMap k (integerCoordinate k j) = chartCoordinate k j := by
  rw [integerCoordinate,chartCoefficientMap_mk k _ _ (isHomogeneous_X ℤ j),chartCoordinate]
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk,Away.val_mk,map_X]

variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem normalized_integer_projective (v : C → R) (k : C) (hk : v k = 1) :
    ∃ ψ : IntDegreeZero k →+* R,
      normalizedProjective v k hk ≫ projectiveIntegerMap C =
        Spec.map (CommRingCat.ofHom ψ) ≫ Proj.awayι _ (X k) (int_pivot_mem k) Nat.zero_lt_one ∧
      ∀ j, ψ (integerCoordinate k j) = v j := by
  let φ := fractionEval k (aeval (R:=ℚ) v).toRingHom (by simp [hk])
  refine ⟨φ.comp (chartCoefficientMap k),?_,fun j => ?_⟩
  · rw [normalizedProjective,Category.assoc,projective_integer_chart,←Category.assoc,
      ←Spec.map_comp,←CommRingCat.ofHom_comp]
  · rw [RingHom.comp_apply,projective_integer_coordinate,chartCoordinate,
      fractionEval_mk _ _ _ _ _ (pivot_mem j)]
    exact aeval_X _ _


variable {W : Scheme.{0}} [IsIntegral W] {F : Type} [Field F] {I : Type} {n : ℕ}
    (A : CartierAtlas W F I n) (L : A.System C)
variable {K : Type} [Field K] [NumberField K]

omit [IsIntegral W] in
theorem system_projective_value (g : W ⟶ Proj (homogeneousSubmodule C ℚ))
    (hg : ∀ i, A.incl i ≫ g = projectivePatch A L i)
    (P : fieldBase K ⟶ W) (p : FieldAtlasLift A P) :
    P ≫ g = normalizedProjective (fieldSystemVector L p) (L.pivot p.index)
      (fieldSystemVector_pivot L p) := by
  have he : P ≫ g = Spec.map (CommRingCat.ofHom p.eval) ≫ projectivePatch A L p.index := by
    refine (congrArg (· ≫ g) p.fac.symm).trans ?_
    rw [Category.assoc,hg]
  rw [he]
  have hp := fieldSystemVector_pivot L p
  have hn : fieldSystemVector L p (L.pivot p.index) ≠ 0 := hp.trans_ne one_ne_zero
  rw [projective_patch_value L p _ hn (by rw [hp,inv_one,one_smul])]
  simp only [projectiveValue,normalizedProjective,hp,inv_one,one_smul]

omit [IsIntegral W] in
theorem system_integer_height [Finite C] (g : W ⟶ Proj (homogeneousSubmodule C ℚ))
    (hg : ∀ i, A.incl i ≫ g = projectivePatch A L i)
    (P : fieldBase K ⟶ W) :
    ∃ (k : C) (ψ : IntDegreeZero k →+* K),
      P ≫ g ≫ projectiveIntegerMap C =
        Spec.map (CommRingCat.ofHom ψ) ≫ Proj.awayι _ (X k) (int_pivot_mem k) Nat.zero_lt_one ∧
      ψ (integerCoordinate k k) = 1 ∧
      absoluteSystemHeight A L (P (IsLocalRing.closedPoint K)) =
        Height.logHeight (fun j => ψ (integerCoordinate k j)) / Module.finrank ℚ K := by
  let p := fieldAtlasLift A P
  let k := L.pivot p.index
  obtain ⟨ψ,hψ,he⟩ := normalized_integer_projective _ k (fieldSystemVector_pivot L p)
  refine ⟨k,ψ,?_,(he k).trans (fieldSystemVector_pivot L p),?_⟩
  · rw [←Category.assoc,system_projective_value A L g hg P p]
    exact hψ
  · rw [absolute_system_height_eq,fieldSystemHeight_eq L p]
    exact congrArg (fun v => Height.logHeight v / Module.finrank ℚ K) (funext he).symm

end SelmerRank.HigherRecord
