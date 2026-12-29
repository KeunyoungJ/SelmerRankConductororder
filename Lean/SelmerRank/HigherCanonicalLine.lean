import SelmerRank.HigherCanonicalComparison

/-! A common generic scalar for the log-canonical and atlas line
coefficients, using local equations and the volume of a chart. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open AlgebraicGeometry Algebra Module KaehlerDifferential CategoryTheory
open scoped Classical TensorProduct
namespace SelmerRank.HigherRecord
open Conductor.Diagonal

variable {W : Scheme.{0}} [IsIntegral W] {F : Type} [Field F] [Algebra ℚ F]
    {I : Type} {n : ℕ} (A : CartierAtlas W F I n)
    [Algebra ℚ W.functionField]

def canonicalLocalData (B : W.IdealSheafData) (b : Basis (Fin n) W.functionField Ω[W.functionField⁄ℚ])
    (c s : W → W.functionField) (cη sη : W.functionField) (i : I) (y : A.Patch i) : Prop :=
  let x := A.incl i y
  let S := W.presheaf.stalk x
  let := ((atlasStalkHom A i y).comp (algebraMap ℚ (A.RingAt i))).toAlgebra
  ∃ (a : S) (z : Fin n → S) (d : Basis (Fin n) S Ω[S⁄ℚ]) (v : Sˣ),
    (⨆ (U : W.affineOpens) (hx : x ∈ U.1), (B.ideal U).map (W.presheaf.germ U.1 x hx).hom) =
      Ideal.span {a} ∧
    (∀ j, d j = D ℚ S (z j)) ∧
    algebraMap S W.functionField v.val = c x * (cη * b.det (fun j => D ℚ W.functionField
      (algebraMap S W.functionField (z j)))) ∧
    algebraMap S W.functionField a = s x * sη

theorem canonical_local_scalar (frame : I → F) (B : W.IdealSheafData)
    (b : Basis (Fin n) W.functionField Ω[W.functionField⁄ℚ])
    (c s : W → W.functionField) (cη sη : W.functionField)
    (k i : I) (y : A.Patch i) (hg : ∀ j, frame j ≠ 0)
    (h : canonicalLocalData A B b c s cη sη i y)
    (ψ : ⋀[F]^n Ω[F⁄ℚ] →ₗ[F] F)
    (hψ : let S := W.presheaf.stalk (A.incl i y)
      let := (atlasStalkHom A i y).toAlgebra
      let := ((atlasStalkHom A i y).comp (algebraMap ℚ (A.RingAt i))).toAlgebra
      let := (atlasStalkField A k i y).toAlgebra
      let := @IsScalarTower.of_algebraMap_eq' ℚ S F _ _ _ _ (atlasStalkField A k i y).toAlgebra
        _ (RingHom.ext_rat _ _)
      ∀ (a : S) (d : Basis (Fin n) S Ω[S⁄ℚ]),
        stalkIdeal B (A.incl i y) = Ideal.span {a} → a ≠ 0 ∧ ∃ u : Sˣ,
          ψ (exteriorPower.ιMulti F n (fun j => KaehlerDifferential.map ℚ ℚ S F (d j))) =
            atlasStalkField A k i y (a * u.val) * frame i) :
    let := (atlasFunctionField A k).toRingHom.toAlgebra
    let x := A.incl i y
    let r := (atlasFunctionField A k).symm (frame (atlasIndex A (genericPoint W))) /
      (atlasFunctionField A k).symm (frame i)
    let t := (atlasFunctionField A k).symm
      (atlasFunctionField A k cη * atlasFunctionField A k sη * frame (atlasIndex A (genericPoint W)) /
        genericDeterminant ψ b)
    genericDeterminant ψ b ≠ 0 ∧ ∃ u : (W.presheaf.stalk x)ˣ,
      c x * s x / r * t = algebraMap _ W.functionField u.val := by
  let x := A.incl i y
  let S := W.presheaf.stalk x
  let := (atlasStalkHom A i y).toAlgebra
  let := ((atlasStalkHom A i y).comp (algebraMap ℚ (A.RingAt i))).toAlgebra
  let := (atlasStalkField A k i y).toAlgebra
  let := (atlasFunctionField A k).toRingHom.toAlgebra
  let : IsScalarTower ℚ S F := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : IsScalarTower ℚ S W.functionField := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : IsScalarTower ℚ W.functionField F := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : IsScalarTower S W.functionField F := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨a,z,d,v,ha,hd,hv,hs⟩ := h
  rw [stalk_ideal_iSup] at ha
  obtain ⟨ha',u,hu⟩ := hψ a d ha
  simp only [hd] at hu
  have hm : Function.Injective (algebraMap S F) :=
    (atlasFunctionField A k).injective.comp (IsFractionRing.injective _ W.functionField)
  have he := canonical_scalar_compare ψ b z a u v (frame i) (frame (atlasIndex A (genericPoint W)))
    ((atlasFunctionField A k).symm (frame (atlasIndex A (genericPoint W))) /
      (atlasFunctionField A k).symm (frame i)) (c x) cη (s x) sη ha' (hg _) (hg _) hm hu hv hs
    (by change atlasFunctionField A k _ = _; rw [map_div₀,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply])
  refine ⟨he.1,v/u,(atlasFunctionField A k).injective ?_⟩
  rw [map_mul,RingEquiv.apply_symm_apply]
  exact he.2


theorem canonical_line_coeff (frame : I → F) (B : W.IdealSheafData)
    (b : Basis (Fin n) W.functionField Ω[W.functionField⁄ℚ])
    (c s : W → W.functionField) (cη sη : W.functionField)
    (k : I) (hg : ∀ j, frame j ≠ 0) (hc : cη ≠ 0) (hs : sη ≠ 0)
    (h : A.IsLogCanonical frame B) (hd : ∀ i y, canonicalLocalData A B b c s cη sη i y) :
    ∃ t : W.functionField, t ≠ 0 ∧ ∀ x : W, ∃ u : (W.presheaf.stalk x)ˣ,
      c x * s x / atlasCoefficient A k frame x * t = algebraMap _ W.functionField u.val := by
  let := (atlasFunctionField A k).toRingHom.toAlgebra
  obtain ⟨ψ,hψ⟩ := atlas_determinant_generator A frame B h k
  let t := (atlasFunctionField A k).symm
      (atlasFunctionField A k cη * atlasFunctionField A k sη * frame (atlasIndex A (genericPoint W)) /
        genericDeterminant ψ b)
  obtain ⟨y,hy⟩ := atlas_generic_mem A k
  have hn := (canonical_local_scalar A frame B b c s cη sη k k y hg (hd k y) ψ (hψ k y)).1
  refine ⟨t,?_,fun x => ?_⟩
  · exact (map_ne_zero_iff _ (atlasFunctionField A k).symm.injective).mpr
      (div_ne_zero (mul_ne_zero (mul_ne_zero
        ((map_ne_zero_iff _ (atlasFunctionField A k).injective).mpr hc)
        ((map_ne_zero_iff _ (atlasFunctionField A k).injective).mpr hs)) (hg _)) hn)
  · let i := atlasIndex A x
    obtain ⟨z,hz⟩ := atlas_index_mem A x
    have he := (canonical_local_scalar A frame B b c s cη sη k i z hg (hd i z) ψ (hψ i z)).2
    change ∃ u : (W.presheaf.stalk x)ˣ, c x * s x /
      ((atlasFunctionField A k).symm (frame (atlasIndex A (genericPoint W))) /
        (atlasFunctionField A k).symm (frame i)) * t = algebraMap _ W.functionField u.val
    rw [←hz]
    exact he

end SelmerRank.HigherRecord
