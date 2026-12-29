import SelmerRank.CubicArchSectionMass
import SelmerRank.CubicSectionIdentity

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
open NumberField CubicSiegel

/-- Changing the sign of the middle variable reverses the determinant.
This identifies the flex normalization with the section used by the
invariant Jacobian and the archimedean stabilizer calculation. -/
theorem cubicSection_sign {F : Type} [Field F] (A B : F) :
    ∃ g : GL (Fin 3) F, (TernaryCubic.ofCoordinates (ternaryCubicWeierstrass A B)).transform g.val =
      TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates A B) := by
  let d : Fin 3 → F := ![1,-1,1]
  have hd : (diagonal d).det ≠ 0 := by simp [Matrix.det_diagonal,Fin.prod_univ_three,d]
  refine ⟨GeneralLinearGroup.mkOfDetNeZero (diagonal d) hd,?_⟩
  apply Function.LeftInverse.injective TernaryCubic.ofCoordinates_coordinates
  change ((TernaryCubic.ofCoordinates (ternaryCubicWeierstrass A B)).transform (diagonal d)).coordinates = _
  rw [cubicDiagonal_transform,TernaryCubic.coordinates_ofCoordinates,TernaryCubic.coordinates_ofCoordinates,
    cubicDiagonalCoeffs_formula]
  funext i
  fin_cases i <;> simp [Fin.prod_univ_three,d,ternaryCubicWeierstrass,cubicWeierstrassCoordinates]

omit [NumberField K] in
theorem cubicSectionEquivalent_arch (f : TernaryCubic K) (hf : f.SectionEquivalent) :
    ∃ (A B : ∀ v : InfinitePlace K, v.Completion) (u : CubicArchGroup K),
      u • (fun v => TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates (A v) (B v))) =
        archEmbed f := by
  obtain ⟨g,A,B,h⟩ := hf
  obtain ⟨s,hs⟩ := cubicSection_sign A B
  have he : f.transform (g*s).val = TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates A B) := by
    rw [Units.val_mul,←TernaryCubic.transform_mul,h,hs]
  refine ⟨fun v => algebraMap K v.Completion A,fun v => algebraMap K v.Completion B,
    (rationalElement (g*s))⁻¹,?_⟩
  have harch : archEmbed (f.transform (g*s).val) = rationalElement (g*s) • archEmbed f :=
    archEmbed_transform _ _
  rw [he] at harch
  refine (congrArg ((rationalElement (g*s))⁻¹ • ·) ?_).trans (inv_smul_smul _ _)
  rw [←harch]
  funext v
  rw [archEmbed,TernaryCubic.coordinates_ofCoordinates]
  congr 1
  funext i
  fin_cases i <;> try rfl
  exact ((map_neg (algebraMap K v.Completion) 1).trans
    (congrArg Neg.neg (map_one (algebraMap K v.Completion)))).symm

theorem cubicArchSection_invariants (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (f : TernaryCubic K) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0)
    (A B : ∀ v : InfinitePlace K, v.Completion) (u : CubicArchGroup K)
    (hu : u • (fun v => TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates (A v) (B v))) = archEmbed f) :
    ∀ v, A v = algebraMap K v.Completion (cubicNormalizedPair f hd).val.1 ∧
      B v = algebraMap K v.Completion (cubicNormalizedPair f hd).val.2 := by
  intro v
  let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
  have he := congrFun hu v
  obtain ⟨G,hG⟩ := ProjGenLinGroup.mk_surjective (u v).unop
  change u v • TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates (A v) (B v)) = archEmbed f v at he
  rw [←show op (ProjGenLinGroup.mk G) = u v from unop_injective hG,cubicProjective_smul_mk] at he
  have h := ternaryCubicTransform_invariants v₀ hInv
    (TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates (A v) (B v))) _ G.det_ne_zero
  rw [he,archEmbed,TernaryCubic.coordinates_ofCoordinates,TernaryCubic.coordinates_ofCoordinates,
    ←ternaryCubicExplicitInvariantPair.evalA_map,←ternaryCubicExplicitInvariantPair.evalB_map,
    (cubicSection_invariant_values _ _).1,(cubicSection_invariant_values _ _).2] at h
  constructor
  · simp only [cubicNormalizedPair,map_div₀,map_pow,map_ofNat]
    rw [h.1]
    field_simp
    ring
  · simp only [cubicNormalizedPair,map_div₀,map_pow,map_ofNat]
    rw [h.2]
    field_simp
    ring

theorem cubicSectionEquivalent_normalized (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (f : TernaryCubic K) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0) (hf : f.SectionEquivalent) :
    ∃ u : CubicArchGroup K, u • (fun v : InfinitePlace K => TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates
        (algebraMap K v.Completion (cubicNormalizedPair f hd).val.1)
        (algebraMap K v.Completion (cubicNormalizedPair f hd).val.2))) = archEmbed f := by
  obtain ⟨A,B,u,hu⟩ := cubicSectionEquivalent_arch f hf
  have hi := cubicArchSection_invariants v₀ hInv f hd A B u hu
  refine ⟨u,?_⟩
  refine Eq.trans (congrArg (u • ·) ?_) hu
  funext v
  rw [(hi v).1,(hi v).2]

end SelmerRank
