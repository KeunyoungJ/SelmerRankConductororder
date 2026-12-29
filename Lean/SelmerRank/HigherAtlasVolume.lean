import Conductor.LogCanonicalBundle

/-! The chart map identifies the fraction field and extends a
regular basis of Kähler differentials to the generic point. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open AlgebraicGeometry Algebra Module KaehlerDifferential
open scoped Classical TensorProduct
namespace SelmerRank.HigherRecord
open Conductor.Diagonal
variable {W : Scheme.{0}} {F : Type} [Field F] [Algebra ℚ F] {I : Type} {n : ℕ}
    (A : CartierAtlas W F I n)

omit [Algebra ℚ F] in
theorem atlas_fraction (i : I) :
    let := (A.ρ i).toAlgebra
    IsFractionRing (A.RingAt i) F := by
  let := (A.ρ i).toAlgebra
  let : IsDomain (A.RingAt i) := Function.Injective.isDomain _ (A.injective i)
  apply (isLocalization_iff _ _).mpr
  refine ⟨?_,?_,?_⟩
  · intro q
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (A.injective i)).mpr
      (nonZeroDivisors.ne_zero q.property))
  · intro z
    obtain ⟨p,q,hq,he⟩ := A.fractions i z
    have hq' : q ∈ nonZeroDivisors (A.RingAt i) :=
      mem_nonZeroDivisors_iff_ne_zero.mpr ((map_ne_zero_iff _ (A.injective i)).mp hq)
    refine ⟨⟨p,⟨q,hq'⟩⟩,?_⟩
    exact ((div_eq_iff hq).mp he).symm
  · intro x y hxy
    exact ⟨1,by simpa only [Submonoid.coe_one,one_mul] using A.injective i hxy⟩


theorem atlas_volume_basis (i : I) (b : Basis (Fin n) (A.RingAt i) Ω[A.RingAt i⁄ℚ]) :
    ∃ d : Basis (Fin n) F Ω[F⁄ℚ], A.volume i b = exteriorPower.ιMulti F n d := by
  let := (A.ρ i).toAlgebra
  let := @IsScalarTower.of_algebraMap_eq' ℚ (A.RingAt i) F _ _ _ _
    (A.ρ i).toAlgebra _ (RingHom.ext_rat _ _)
  let : IsFractionRing (A.RingAt i) F := atlas_fraction A i
  let : FormallyEtale (A.RingAt i) F := FormallyEtale.of_isLocalization (nonZeroDivisors _)
  let d := (b.baseChange F).map (tensorKaehlerEquivOfFormallyEtale ℚ (A.RingAt i) F)
  refine ⟨d,?_⟩
  dsimp only [CartierAtlas.volume]
  apply congrArg (fun z : Fin n → Ω[F⁄ℚ] => exteriorPower.ιMulti F n z)
  funext a
  change _ = (b.baseChange F).map (tensorKaehlerEquivOfFormallyEtale ℚ (A.RingAt i) F) a
  rw [Basis.map_apply,Basis.baseChange_apply,
    tensorKaehlerEquivOfFormallyEtale_apply,mapBaseChange_tmul,one_smul]


theorem atlas_log_volume (frame : I → F) (B : W.IdealSheafData)
    (h : A.IsLogCanonical frame B) :
    ∃ ω : ⋀[F]^n Ω[F⁄ℚ], ω ≠ 0 ∧ ∀ i, ∃ (f : A.RingAt i) (u : (A.RingAt i)ˣ)
      (d : Basis (Fin n) F Ω[F⁄ℚ]), A.IsEquation B i f ∧
      (A.ρ i f * frame i * A.ρ i u) • ω = exteriorPower.ιMulti F n d := by
  obtain ⟨ω,hω,h⟩ := h
  refine ⟨ω,hω,fun i => ?_⟩
  obtain ⟨f,b,u,hf,he⟩ := h i
  obtain ⟨d,hd⟩ := atlas_volume_basis A i b
  exact ⟨f,u,d,hf,he.trans hd⟩

theorem atlas_volume_ratio (frame : I → F) (B : W.IdealSheafData)
    (h : A.IsLogCanonical frame B) :
    ∃ ω : ⋀[F]^n Ω[F⁄ℚ], ω ≠ 0 ∧ ∀ i, ∃ (f : A.RingAt i) (u : (A.RingAt i)ˣ)
      (d : Basis (Fin n) F Ω[F⁄ℚ]), A.IsEquation B i f ∧
        A.ρ i f * frame i * A.ρ i u * exteriorPower.alternatingMapLinearEquiv d.det ω = 1 := by
  obtain ⟨ω,hω,h⟩ := atlas_log_volume A frame B h
  refine ⟨ω,hω,fun i => ?_⟩
  obtain ⟨f,u,d,hf,he⟩ := h i
  refine ⟨f,u,d,hf,?_⟩
  have hd := congrArg (exteriorPower.alternatingMapLinearEquiv d.det) he
  rw [map_smul,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,Basis.det_self] at hd
  exact hd

end SelmerRank.HigherRecord
