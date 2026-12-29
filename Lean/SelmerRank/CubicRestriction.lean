import SelmerRank.CubicDescent
import SelmerRank.FieldRestrictionH1

/-! Restriction of cubic orbit classes and the local Kummer condition.
Both the cubic coefficients and the geometric transporter are mapped along
the specified embeddings. The comparison is independent of their choice. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
noncomputable section

open Matrix MulOpposite MulAction WeierstrassCurve
open scoped Classical MatrixGroups NumberField

namespace SelmerRank.CubicDescent
open CubicFlex
open CubicRational (baseChange baseChange_smul gal)

variable {F M : Type} [Field F] [Field M] [CharZero F] [CharZero M] [Algebra F M]
  (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
  {f : TernaryCubic F} (t : SectionTransport W f)
local notation "Ω" => AlgebraicClosure F
local notation "N" => AlgebraicClosure M
local notation "ι" => algebraMap F Ω
local notation "k" => algebraMap F M
local notation "l" => algebraMap M N
variable (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure M)

theorem rho_equivOfEq (V : WeierstrassCurve F) [V.IsShortNF] [V.IsElliptic]
    (e : W = V) (P : Torsion W) :
    rho W P = rho V ⟨Affine.Point.equivOfEq e P.val,by rw [←map_nsmul,P.property,map_zero]⟩ := by
  subst V
  rfl

theorem rho_restriction (P : GeometricTorsion W 3) :
    ProjGenLinGroup.map i.toRingHom (rho (W⁄Ω) P) =
      rho ((W⁄M)⁄N) ⟨restrictionPointMap W i P.val,
        by rw [←map_nsmul,P.property,map_zero]⟩ := by
  rw [rho_map]
  exact rho_equivOfEq (W⁄N) ((W⁄M)⁄N) (map_baseChange W (Algebra.ofId M N)).symm _

omit [CharZero F] [CharZero M] in
theorem baseChange_restriction (x : TernaryCubic F) :
    baseChange i.toRingHom (baseChange ι x) = baseChange l (baseChange k x) := by
  simp [CubicRational.baseChange,TernaryCubic.coordinates_ofCoordinates,i.commutes,
    IsScalarTower.algebraMap_apply F M N]

def baseTransport : SectionTransport (W⁄M) (baseChange k f) where
  g := ProjGenLinGroup.map i.toRingHom t.g
  spec := by
    have he := congrArg (CubicRational.baseChange i.toRingHom) t.spec
    rw [baseChange_smul,baseChange_restriction,baseChange_restriction,section_baseChange k] at he
    exact he

omit [CharZero F] [CharZero M] in
theorem gal_restriction (σ : GaloisAut M) (g : PGL(Fin 3,Ω)) :
    gal σ (ProjGenLinGroup.map i.toRingHom g) =
      ProjGenLinGroup.map i.toRingHom (gal (restriction i σ) g) := by
  obtain ⟨A,rfl⟩ := ProjGenLinGroup.mk_surjective g
  simp only [gal,ProjGenLinGroup.map_mk]
  apply congrArg ProjGenLinGroup.mk
  apply Units.ext
  exact Matrix.ext fun a b => (restriction_commutes i σ (A.val a b)).symm

theorem cocycle_baseTransport :
    cocycle (W⁄M) (baseTransport W t i) = fieldRestrictCocycle W i 3 (cocycle W t) := by
  apply TorsionCocycle.ext
  intro σ
  let P : GeometricTorsion W 3 :=
    ⟨(cocycle W t).val (restriction i σ),(cocycle W t).torsion _⟩
  have he : (baseTransport W t i).g⁻¹ * gal σ (baseTransport W t i).g =
      ProjGenLinGroup.map i.toRingHom (rho (W⁄Ω) P) := by
    rw [show rho (W⁄Ω) P = _ from rho_cocycle W t (restriction i σ),map_mul,map_inv]
    dsimp only [baseTransport]
    rw [gal_restriction]
  exact congrArg Subtype.val (rho_injective ((W⁄M)⁄N)
    ((rho_cocycle (W⁄M) (baseTransport W t i) σ).trans (he.trans (rho_restriction W i P))))

theorem orbitClass_baseTransport :
    orbitClass (W⁄M) (baseTransport W t i) = fieldRestrictH1 W i 3 (orbitClass W t) := by
  rw [orbitClass,cocycle_baseTransport]
  rfl

omit [W.IsShortNF] [W.IsElliptic] in
theorem kummer_range_iff {m : ℕ} (d : DivisionPointInput W m) (a : TorsionH1 W m) :
    a ∈ Set.range (kummerClass W d) ↔ levelRaise (dvd_zero m) a = 0 := by
  constructor
  · rintro ⟨P,rfl⟩
    change cocycleClass (cocycleRaise (dvd_zero m) (kummerCocycle W P _ _)) = 0
    rw [cocycleClass_eq_zero]
    exact ⟨divisionPoint W d P,zero_nsmul _,fun _ => rfl⟩
  · induction a using Quotient.inductionOn with
    | _ c =>
      intro ha
      change cocycleClass (cocycleRaise (dvd_zero m) c) = 0 at ha
      obtain ⟨Q,_,hQ⟩ := (cocycleClass_eq_zero _).mp ha
      change ∀ σ, c.val σ = coboundary W Q σ at hQ
      have hf : ∀ σ, galoisPointMap W σ (m • Q) = m • Q := by
        intro σ
        apply sub_eq_zero.mp
        rw [map_nsmul,← nsmul_sub]
        change m • coboundary W Q σ = 0
        rw [←hQ]
        exact c.torsion σ
      obtain ⟨P,hP⟩ := (rationalPointMap_range_iff_fixed W (m • Q)).mpr hf
      refine ⟨P,?_⟩
      rw [kummerClass_eq_of_lift W d P Q hP.symm]
      apply Quotient.sound
      refine ⟨0,by simp,fun σ => ?_⟩
      change coboundary W Q σ = c.val σ + coboundary W 0 σ
      rw [hQ σ]
      simp [coboundary]

theorem localKummerImage_iff (d : DivisionPointInput (W⁄M) 3) :
    localKummerImage W i (orbitClass W t) ↔
      orbitClass (W⁄M) (baseTransport W t i) ∈ Set.range (kummerClass (W⁄M) d) := by
  rw [localImage_iff_fieldRestrict_zero,fieldRestrictH1_raise,
    kummer_range_iff,orbitClass_baseTransport]

/-- One may compute the local class using any transporter of the base-changed cubic. -/
theorem orbitClass_restrict (u : SectionTransport (W⁄M) (baseChange k f)) :
    fieldRestrictH1 W i 3 (orbitClass W t) = orbitClass (W⁄M) u := by
  rw [←orbitClass_baseTransport,orbitClass_eq_iff]

end SelmerRank.CubicDescent
