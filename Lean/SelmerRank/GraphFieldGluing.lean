import SelmerRank.GraphFieldPoint

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open scoped Classical

namespace SelmerRank

open Conductor.Diagonal Conductor.Diagonal.Graph Conductor.Diagonal.Parametrization
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type} [Field K] [NumberField K]

/-- The degree-zero evaluation before normalizing a nonzero pivot. -/
def unscaledFraction {ι : Type} (v : ι → K) (p : MvPolynomial ι ℚ)
    (hp : aeval v p ≠ 0) : Away (homogeneousSubmodule ι ℚ) p →+* K :=
  (IsLocalization.Away.lift (S := Localization.Away p) p (g := (aeval v).toRingHom)
    (isUnit_iff_ne_zero.mpr hp)).comp (algebraMap _ (Localization.Away p))

theorem unscaledFraction_mk {ι : Type} (v : ι → K) (k : ι) (hk : v k ≠ 0)
    (d : ℕ) (f : MvPolynomial ι ℚ) (hf : f.IsHomogeneous d) :
    unscaledFraction v (X k) (by simpa using hk)
      (Away.mk _ (pivot_mem k) d f (by simpa using hf)) = aeval v f / v k ^ d := by
  simp only [unscaledFraction,RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,
    Away.val_mk,Localization.mk_eq_mk']
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  simp only [map_pow,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X]
  field_simp

theorem normalizedFraction_eq_unscaled {ι : Type} (v : ι → K) (k : ι) (hk : v k ≠ 0) :
    fractionEval k (aeval ((v k)⁻¹ • v)).toRingHom (by simp [hk]) =
      unscaledFraction v (X k) (by simpa using hk) := by
  ext1 z
  obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective _ (pivot_mem k) z
  have hhom : f.IsHomogeneous d := by
    simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
  rw [fractionEval_mk _ _ _ _ _ hhom,unscaledFraction_mk v k hk _ _ hhom]
  change aeval ((v k)⁻¹ • v) f = _
  simp only [aeval_def,← eval_map]
  rw [Graph.eval_scale (hhom.map _),inv_pow,div_eq_mul_inv,mul_comm]

theorem unscaledFraction_comp {ι : Type} (v : ι → K) (k l : ι)
    (hk : v k ≠ 0) (p : MvPolynomial ι ℚ) (he : p = X k * X l)
    (hp : aeval v p ≠ 0) :
    (unscaledFraction v p hp).comp (awayMap _ (pivot_mem l) he) =
      unscaledFraction v (X k) (by simpa using hk) := by
  ext1 z
  obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective _ (pivot_mem k) z
  have hhom : f.IsHomogeneous d := by
    simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
  rw [RingHom.comp_apply,awayMap_mk,unscaledFraction_mk v k hk _ _ hhom]
  simp only [unscaledFraction,RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,
    Away.val_mk,Localization.mk_eq_mk']
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  simp only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe,he,map_pow,map_mul,aeval_X,mul_pow]
  field_simp

variable {n : ℕ}

theorem fieldAmbientMap_glues (x : Fin n → K) (k l : Index n) (hk : affine x k ≠ 0)
    (hl : affine x l ≠ 0) :
    fieldAmbientMap x k hk = fieldAmbientMap x l hl := by
  let v := affine x
  have hp : aeval v (X k * X l : MvPolynomial (Index n) ℚ) ≠ 0 := by simp [v,hk,hl]
  change Spec.map (CommRingCat.ofHom (fractionEval k _ _)) ≫
      Proj.awayι _ (X k) (pivot_mem k) Nat.zero_lt_one =
    Spec.map (CommRingCat.ofHom (fractionEval l _ _)) ≫
      Proj.awayι _ (X l) (pivot_mem l) Nat.zero_lt_one
  rw [normalizedFraction_eq_unscaled v k hk,normalizedFraction_eq_unscaled v l hl,
    ← unscaledFraction_comp v k l hk _ rfl hp,
    ← unscaledFraction_comp v l k hl _ (mul_comm _ _) hp,
    CommRingCat.ofHom_comp,CommRingCat.ofHom_comp,Spec.map_comp,Spec.map_comp,
    Category.assoc,Category.assoc,Proj.SpecMap_awayMap_awayι,Proj.SpecMap_awayMap_awayι]

theorem fieldGraphMorphism_ambient_at (x : Fin n → K) (hx : affine x ≠ 0)
    (k : Index n) (hk : affine x k ≠ 0) :
    fieldGraphMorphism x hx ≫ embedding n = fieldAmbientMap x k hk := by
  rw [fieldGraphMorphism_ambient]
  exact fieldAmbientMap_glues _ _ _ _ _

end SelmerRank
