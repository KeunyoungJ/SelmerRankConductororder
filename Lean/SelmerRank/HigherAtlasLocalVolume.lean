import SelmerRank.HigherAtlasVolume
import SelmerRank.HigherAtlasStalk

/-! Carry a chart differential basis through localization to the
stalk and then to the function field. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open AlgebraicGeometry CategoryTheory Algebra Module KaehlerDifferential
open scoped Classical TensorProduct
namespace SelmerRank.HigherRecord
open Conductor.Diagonal

section Maps
variable {R S T : Type} [CommRing R] [CommRing S] [Field T]
  [Algebra ℚ R] [Algebra ℚ S] [Algebra ℚ T]
  [Algebra R S] [Algebra R T] [Algebra S T]
  [IsScalarTower ℚ R S] [IsScalarTower ℚ R T] [IsScalarTower ℚ S T] [IsScalarTower R S T]

theorem differential_compose (v : Ω[R⁄ℚ]) :
    KaehlerDifferential.map ℚ ℚ S T (KaehlerDifferential.map ℚ ℚ R S v) =
      KaehlerDifferential.map ℚ ℚ R T v := by
  have he : ((KaehlerDifferential.map ℚ ℚ S T).restrictScalars R).comp
      (KaehlerDifferential.map ℚ ℚ R S) = KaehlerDifferential.map ℚ ℚ R T := by
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    change KaehlerDifferential.map ℚ ℚ S T (KaehlerDifferential.map ℚ ℚ R S (D ℚ R x)) =
      KaehlerDifferential.map ℚ ℚ R T (D ℚ R x)
    rw [map_D,map_D,map_D,IsScalarTower.algebraMap_apply R S T]
  exact DFunLike.congr_fun he v

theorem local_basis_image [FormallyEtale R S] {n : ℕ} (b : Basis (Fin n) R Ω[R⁄ℚ]) :
    ∃ d : Basis (Fin n) S Ω[S⁄ℚ], ∀ i, d i = KaehlerDifferential.map ℚ ℚ R S (b i) := by
  refine ⟨(b.baseChange S).map (tensorKaehlerEquivOfFormallyEtale ℚ R S),fun i => ?_⟩
  rw [Basis.map_apply,Basis.baseChange_apply,
    tensorKaehlerEquivOfFormallyEtale_apply,mapBaseChange_tmul,one_smul]

end Maps


variable {W : Scheme.{0}} [IsIntegral W] {F : Type} [Field F] {I : Type} {n : ℕ}
    (A : CartierAtlas W F I n)

def atlasStalkHom (i : I) (y : A.Patch i) : A.RingAt i →+* W.presheaf.stalk (A.incl i y) :=
  letI : IsOpenImmersion (A.incl i) := A.immersion i
  (inv ((A.incl i).stalkMap y)).hom.comp (StructureSheaf.toStalk (CommRingCat.of (A.RingAt i)) y).hom

def atlasStalkField (k i : I) (y : A.Patch i) : W.presheaf.stalk (A.incl i y) →+* F :=
  (atlasFunctionField A k).toRingHom.comp (algebraMap (W.presheaf.stalk (A.incl i y)) W.functionField)

theorem atlas_stalk_hom (k i : I) (y : A.Patch i) :
    (atlasStalkField A k i y).comp (atlasStalkHom A i y) = A.ρ i :=
  RingHom.ext (atlas_stalk_eval A k i y)

omit [IsIntegral W] in
theorem atlas_stalk_localization (i : I) (y : A.Patch i) :
    let := (atlasStalkHom A i y).toAlgebra
    IsLocalization (show PrimeSpectrum (A.RingAt i) from y).asIdeal.primeCompl (W.presheaf.stalk (A.incl i y)) := by
  let : IsOpenImmersion (A.incl i) := A.immersion i
  let e := (asIso ((A.incl i).stalkMap y)).symm.commRingCatIsoToRingEquiv
  let : Algebra (A.RingAt i) ((A.Patch i).presheaf.stalk y) :=
    StructureSheaf.stalkAlgebra (CommRingCat.of (A.RingAt i)) y
  exact (IsLocalization.isLocalization_iff_of_ringEquiv _ e).mp
    (StructureSheaf.IsLocalization.to_stalk (CommRingCat.of (A.RingAt i)) y)


variable [Algebra ℚ F]

/-- The regular chart basis remains a basis at the selected point.
The map to the function field is the one induced by the stalk. -/
theorem atlas_stalk_basis (k i : I) (y : A.Patch i)
    (b : Basis (Fin n) (A.RingAt i) Ω[A.RingAt i⁄ℚ]) :
    let S := W.presheaf.stalk (A.incl i y)
    let := (atlasStalkHom A i y).toAlgebra
    let := ((atlasStalkHom A i y).comp (algebraMap ℚ (A.RingAt i))).toAlgebra
    let := (atlasStalkField A k i y).toAlgebra
    let := @IsScalarTower.of_algebraMap_eq' ℚ S F _ _ _ _ (atlasStalkField A k i y).toAlgebra
      _ (RingHom.ext_rat _ _)
    ∃ d : Basis (Fin n) S Ω[S⁄ℚ], A.volume i b =
      exteriorPower.ιMulti F n (fun a => KaehlerDifferential.map ℚ ℚ S F (d a)) := by
  let S := W.presheaf.stalk (A.incl i y)
  let := (atlasStalkHom A i y).toAlgebra
  let := ((atlasStalkHom A i y).comp (algebraMap ℚ (A.RingAt i))).toAlgebra
  let := (atlasStalkField A k i y).toAlgebra
  let := (A.ρ i).toAlgebra
  let : IsScalarTower ℚ S F := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : IsScalarTower ℚ (A.RingAt i) S := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower ℚ (A.RingAt i) F := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : IsScalarTower (A.RingAt i) S F :=
    IsScalarTower.of_algebraMap_eq' (atlas_stalk_hom A k i y).symm
  let := atlas_stalk_localization A i y
  let : FormallyEtale (A.RingAt i) S := FormallyEtale.of_isLocalization
    (show PrimeSpectrum (A.RingAt i) from y).asIdeal.primeCompl
  obtain ⟨d,hd⟩ := local_basis_image (S := S) b
  refine ⟨d,?_⟩
  dsimp only [CartierAtlas.volume]
  apply congrArg (fun z : Fin n → Ω[F⁄ℚ] => exteriorPower.ιMulti F n z)
  funext a
  change _ = KaehlerDifferential.map ℚ ℚ S F (d a)
  rw [hd,differential_compose]


theorem atlas_stalk_log_volume (frame : I → F) (B : W.IdealSheafData)
    (h : A.IsLogCanonical frame B) (k : I) :
    ∃ ω : ⋀[F]^n Ω[F⁄ℚ], ω ≠ 0 ∧ ∀ (i : I) (y : A.Patch i),
      let S := W.presheaf.stalk (A.incl i y)
      let := (atlasStalkHom A i y).toAlgebra
      let := ((atlasStalkHom A i y).comp (algebraMap ℚ (A.RingAt i))).toAlgebra
      let := (atlasStalkField A k i y).toAlgebra
      let := @IsScalarTower.of_algebraMap_eq' ℚ S F _ _ _ _ (atlasStalkField A k i y).toAlgebra
        _ (RingHom.ext_rat _ _)
      ∃ (f : A.RingAt i) (u : Sˣ) (d : Basis (Fin n) S Ω[S⁄ℚ]),
        A.IsEquation B i f ∧
        (atlasStalkField A k i y (atlasStalkHom A i y f) * frame i *
          atlasStalkField A k i y u) • ω =
          exteriorPower.ιMulti F n (fun a => KaehlerDifferential.map ℚ ℚ S F (d a)) := by
  obtain ⟨ω,hω,h⟩ := h
  refine ⟨ω,hω,fun i y => ?_⟩
  obtain ⟨f,b,u,hf,he⟩ := h i
  obtain ⟨d,hd⟩ := atlas_stalk_basis A k i y b
  refine ⟨f,u.map (atlasStalkHom A i y),d,hf,?_⟩
  rw [← hd,← he]
  exact congrArg (fun z : F => z • ω)
    (congrArg₂ (· * ·) (congrArg (· * frame i) (atlas_stalk_eval A k i y f))
      (atlas_stalk_eval A k i y u))

end SelmerRank.HigherRecord
