import SelmerRank.CubicTorsion

/-! For a cubic with a fixed geometric transporter to the short
section we construct a continuous three-torsion cocycle. Its cohomology
class determines the rational orbit. The rational stabilizer is the group
of rational three-torsion points even when the cubic has no rational flex. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

noncomputable section
open Matrix MulOpposite MulAction WeierstrassCurve
open scoped Classical MatrixGroups NumberField

namespace SelmerRank.CubicDescent
open CubicFlex
open CubicRational (baseChange baseChange_injective baseChange_smul gal gal_lc gal_mul)

variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
  [W.IsShortNF] [W.IsElliptic]
local notation "Ω" => AlgebraicClosure F
local notation "V" => W⁄Ω
local notation "S" => Stabilizer V
local notation "ι" => algebraMap F Ω
local notation "G" => PGL(Fin 3,Ω)

omit [CharZero F] in
theorem section_baseChange {E : Type} [Field E] (φ : F →+* E) (A B : F) :
    baseChange φ (sectionModel A B) = sectionModel (φ A) (φ B) := by
  rw [CubicRational.baseChange,sectionModel,TernaryCubic.coordinates_ofCoordinates,sectionModel]
  congr 1
  funext i
  fin_cases i <;> simp [cubicWeierstrassCoordinates]

/-- A geometric change of variables from the given cubic to the short section. -/
abbrev SectionTransport (f : TernaryCubic F) :=
  CubicRational.Transport (sectionModel W.a₄ W.a₆) f

variable {f h : TernaryCubic F} (t : SectionTransport W f) (u : SectionTransport W h)

omit [CharZero F] [W.IsShortNF] [W.IsElliptic] in
theorem section_spec :
    op t.g • baseChange ι f = sectionModel (V).a₄ (V).a₆ :=
  t.spec.trans (section_baseChange ι _ _)

omit [CharZero F] [W.IsShortNF] [W.IsElliptic] in
theorem section_back :
    op t.g⁻¹ • sectionModel (V).a₄ (V).a₆ = baseChange ι f := by
  rw [op_inv,←section_spec W t,inv_smul_smul]

def diff (σ : GaloisAut F) : S :=
  ⟨op (t.g⁻¹ * gal σ t.g),by
    rw [mem_stabilizer_iff,op_mul,mul_smul,section_back W t]
    exact (t.conjugate σ).trans (section_baseChange ι _ _)⟩

theorem diff_mul (σ τ : GaloisAut F) :
    diff W t (σ*τ) = geometricGalois W σ (diff W t τ) * diff W t σ := by
  apply Subtype.ext
  apply unop_injective
  change t.g⁻¹ * gal (σ*τ) t.g =
    (t.g⁻¹ * gal σ t.g) * gal σ (t.g⁻¹ * gal τ t.g)
  rw [gal_mul,map_mul,map_inv]
  group

omit [CharZero F] [W.IsShortNF] [W.IsElliptic] in
theorem diff_lc : IsLocallyConstant (diff W t) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  exact ((gal_lc t.g).eventually_eq σ).mono fun τ he =>
    Subtype.ext (congrArg (fun a => op (t.g⁻¹*a)) he)

def cocycle : TorsionCocycle W 3 where
  val σ := (geometricEquiv W (diff W t σ)).val
  locallyConstant := (diff_lc W t).comp fun s => (geometricEquiv W s).val
  torsion σ := (geometricEquiv W (diff W t σ)).property
  cocycle σ τ := by rw [diff_mul,geometricEquiv_mul,geometricEquiv_galois,add_comm]

def orbitClass : TorsionH1 W 3 := Quotient.mk _ (cocycle W t)

/-- The geometric transporter u.g * s * t.g⁻¹ is rational precisely when
the cocycles differ by the coboundary of the corresponding torsion point. -/
theorem fixed_iff (s : S) :
    projectiveLinearFixed (u.g * s.val.unop * t.g⁻¹) ↔
      ∀ σ, (cocycle W t).val σ =
        (cocycle W u).val σ + coboundary W (geometricEquiv W s).val σ := by
  apply forall_congr'
  intro σ
  have ha : (cocycle W t).val σ =
        (cocycle W u).val σ + coboundary W (geometricEquiv W s).val σ ↔
      diff W t σ * s = geometricGalois W σ s * diff W u σ := by
    rw [← (geometricEquiv W).injective.eq_iff,← Subtype.val_inj,
      geometricEquiv_mul,geometricEquiv_mul,geometricEquiv_galois]
    change _ ↔ (cocycle W t).val σ + (geometricEquiv W s).val =
      galoisPointMap W σ (geometricEquiv W s).val + (cocycle W u).val σ
    rw [coboundary,←add_sub_assoc,eq_sub_iff_add_eq,add_comm ((cocycle W u).val σ)]
  rw [ha,← Subtype.val_inj,← unop_injective.eq_iff]
  let a := t.g
  let b := u.g
  let z := s.val.unop
  let γ := gal σ
  change γ (b*z*a⁻¹) = b*z*a⁻¹ ↔ z*(a⁻¹*γ a) = b⁻¹*γ b*γ z
  have hi : Function.Injective (fun x : G => b⁻¹*x*γ a) :=
    fun _ _ heq => mul_left_cancel (mul_right_cancel heq)
  rw [map_mul,map_mul,map_inv,← hi.eq_iff]
  simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  exact eq_comm

theorem orbitClass_eq_iff_fixed :
    orbitClass W t = orbitClass W u ↔
      ∃ s : S, projectiveLinearFixed (u.g * s.val.unop * t.g⁻¹) := by
  constructor
  · intro heq
    obtain ⟨Q,hQ,hc⟩ := Quotient.exact heq
    obtain ⟨s,hs⟩ := (geometricEquiv W).surjective ⟨Q,hQ⟩
    exact ⟨s,(fixed_iff W t u s).mpr (by rw [hs]; exact hc)⟩
  · rintro ⟨s,hs⟩
    exact Quotient.sound ⟨(geometricEquiv W s).val,(geometricEquiv W s).property,
      (fixed_iff W t u s).mp hs⟩

omit [CharZero F] [W.IsShortNF] [W.IsElliptic] in
theorem transporter_iff (q : PGL(Fin 3,F)) :
    op q • h = f ↔ ∃ s : S, ProjGenLinGroup.map ι q = u.g * s.val.unop * t.g⁻¹ := by
  rw [← (baseChange_injective ι).eq_iff,baseChange_smul]
  constructor
  · intro hq
    let s : S := ⟨op (u.g⁻¹ * ProjGenLinGroup.map ι q * t.g),by
      rw [mem_stabilizer_iff,op_mul,op_mul,mul_smul,mul_smul,section_back W u,
        hq,section_spec W t]⟩
    refine ⟨s,?_⟩
    change _ = u.g * (u.g⁻¹ * ProjGenLinGroup.map ι q * t.g) * t.g⁻¹
    group
  · rintro ⟨s,hs⟩
    rw [hs,op_mul,op_mul,op_unop,mul_smul,mul_smul,section_spec W u,
      show s.val • sectionModel (V).a₄ (V).a₆ = _ from s.property,section_back W t]

/-- This criterion includes independence of the choice of geometric transporter. -/
theorem orbitClass_eq_iff :
    orbitClass W t = orbitClass W u ↔
      orbitRel (PGL(Fin 3,F))ᵐᵒᵖ (TernaryCubic F) f h := by
  rw [orbitClass_eq_iff_fixed]
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨q,hq⟩ := (projectiveLinear_fixed_iff_range _).mp hs
    exact ⟨op q,(transporter_iff W t u q).mpr ⟨s,hq⟩⟩
  · rintro ⟨q,hq⟩
    obtain ⟨s,hs⟩ := (transporter_iff W t u q.unop).mp hq
    exact ⟨s,(projectiveLinear_fixed_iff_range _).mpr ⟨q.unop,hs⟩⟩

theorem self_fixed_iff (s : S) :
    projectiveLinearFixed (t.g * s.val.unop * t.g⁻¹) ↔
      (geometricEquiv W s).val ∈ Set.range (rationalPointMap W) := by
  rw [fixed_iff W t t,rationalPointMap_range_iff_fixed]
  apply forall_congr'
  intro σ
  rw [eq_comm,add_eq_left,coboundary,sub_eq_zero]


abbrev RationalStabilizer (f : TernaryCubic F) := stabilizer (PGL(Fin 3,F))ᵐᵒᵖ f

/-- Every geometric stabilizer element fixed after transport corresponds
to a rational three-torsion point on W. -/
theorem stabilizer_iff (q : PGL(Fin 3,F)) :
    op q • f = f ↔ ∃ P : Torsion W,
      ProjGenLinGroup.map ι q = t.g * ProjGenLinGroup.map ι (rho W P) * t.g⁻¹ := by
  rw [transporter_iff W t t]
  constructor
  · rintro ⟨s,hs⟩
    have hfix := (projectiveLinear_fixed_iff_range _).mpr ⟨q,hs⟩
    obtain ⟨P,hP⟩ := (self_fixed_iff W t s).mp hfix
    have hp : 3 • P = 0 := by
      apply rationalPointMap_injective W
      rw [map_nsmul,hP,(geometricEquiv W s).property,map_zero]
    refine ⟨⟨P,hp⟩,?_⟩
    have he : ProjGenLinGroup.map ι (rho W ⟨P,hp⟩) = s.val.unop := by
      rw [rho_rational,←rho_geometricEquiv W s]
      exact congrArg (rho V) (Subtype.ext hP)
    rw [he,hs]
  · rintro ⟨P,hP⟩
    rw [rho_rational] at hP
    exact ⟨_,hP⟩

theorem exists_rationalRho (P : Torsion W) :
    ∃ q : RationalStabilizer f,
      ProjGenLinGroup.map ι q.val.unop = t.g * ProjGenLinGroup.map ι (rho W P) * t.g⁻¹ := by
  let Q : GeometricTorsion W 3 :=
    ⟨rationalPointMap W P.val,by rw [←map_nsmul,P.property,map_zero]⟩
  let s := (geometricEquiv W).symm Q
  have hs : geometricEquiv W s = Q := Equiv.apply_symm_apply _ _
  have hfix := (self_fixed_iff W t s).mpr (by rw [hs]; exact ⟨P.val,rfl⟩)
  obtain ⟨q,hq⟩ := (projectiveLinear_fixed_iff_range _).mp hfix
  refine ⟨⟨op q,(transporter_iff W t t q).mpr ⟨s,hq⟩⟩,?_⟩
  rw [←rho_geometricEquiv W s,hs] at hq
  rw [rho_rational]
  exact hq

def rationalRho (P : Torsion W) : RationalStabilizer f := (exists_rationalRho W t P).choose

theorem rationalRho_spec (P : Torsion W) :
    ProjGenLinGroup.map ι (rationalRho W t P).val.unop =
      t.g * ProjGenLinGroup.map ι (rho W P) * t.g⁻¹ :=
  (exists_rationalRho W t P).choose_spec

theorem rationalRho_bijective : Function.Bijective (rationalRho W t) := by
  constructor
  · intro P Q he
    have hP := rationalRho_spec W t P
    rw [he,rationalRho_spec] at hP
    exact rho_injective W (projectiveLinear_base_injective
      (mul_left_cancel (mul_right_cancel hP.symm)))
  · intro q
    obtain ⟨P,hP⟩ := (stabilizer_iff W t q.val.unop).mp q.property
    refine ⟨P,Subtype.ext (unop_injective (projectiveLinear_base_injective (F:=F) ?_))⟩
    rw [rationalRho_spec,hP]

def rationalStabilizerEquiv :
    killedSubgroup W.toAffine.Point 3 ≃+ Additive (RationalStabilizer f) where
  toFun P := Additive.ofMul (rationalRho W t P)
  invFun q := (Equiv.ofBijective _ (rationalRho_bijective W t)).symm q.toMul
  left_inv P := (Equiv.ofBijective _ (rationalRho_bijective W t)).symm_apply_apply P
  right_inv q := congrArg Additive.ofMul
    ((Equiv.ofBijective _ (rationalRho_bijective W t)).apply_symm_apply q.toMul)
  map_add' P Q := by
    apply congrArg Additive.ofMul
    apply Subtype.ext
    apply unop_injective
    apply projectiveLinear_base_injective (F:=F)
    let A : Torsion W := P
    let B : Torsion W := Q
    let C : Torsion W := ⟨A.val+B.val,by rw [nsmul_add,A.property,B.property,add_zero]⟩
    change ProjGenLinGroup.map ι (rationalRho W t C).val.unop =
      ProjGenLinGroup.map ι ((rationalRho W t B).val.unop * (rationalRho W t A).val.unop)
    rw [map_mul,rationalRho_spec,rationalRho_spec,rationalRho_spec,
      show rho W C = rho W B * rho W A from rho_add_rev W A B,map_mul]
    group

include t in
theorem rationalStabilizer_card :
    Nat.card (RationalStabilizer f) = Nat.card {P : W.toAffine.Point // 3 • P = 0} :=
  Nat.card_congr (Equiv.ofBijective _ (rationalRho_bijective W t)).symm

theorem rho_cocycle (σ : GaloisAut F) :
    rho V ⟨(cocycle W t).val σ,(cocycle W t).torsion σ⟩ = t.g⁻¹ * gal σ t.g :=
  rho_geometricEquiv W (diff W t σ)

/-- A prescribed cocycle is represented by the cubic whenever it is
realized on a single geometric transporter to the section. -/
theorem orbitClass_eq_of_transport (c : TorsionCocycle W 3) (g : G)
    (hg : op g • baseChange ι f = sectionModel (V).a₄ (V).a₆)
    (hc : ∀ σ, g⁻¹ * gal σ g = rho V ⟨c.val σ,c.torsion σ⟩) :
    orbitClass W t = Quotient.mk (torsionCocycleSetoid W 3) c := by
  let t' : SectionTransport W f := ⟨g,hg.trans (section_baseChange ι _ _).symm⟩
  refine ((orbitClass_eq_iff W t t').mpr ⟨1,one_smul _ _⟩).trans ?_
  apply Quotient.sound
  refine ⟨0,by simp,fun σ => ?_⟩
  simp only [coboundary,map_zero,sub_zero,add_zero]
  exact congrArg Subtype.val (rho_injective V ((rho_cocycle W t' σ).trans (hc σ)))

/-- The actual orbit quotient on any restricted subfamily. -/
abbrev OrbitQuotient {E : Type} [Field E] (P : TernaryCubic E → Prop) :=
  Quotient (Setoid.comap (Subtype.val : {f : TernaryCubic E // P f} → TernaryCubic E)
    (orbitRel (PGL(Fin 3,E))ᵐᵒᵖ (TernaryCubic E)))

def embedding (P : TernaryCubic F → Prop) (tr : ∀ f : {f // P f}, SectionTransport W f.val) :
    OrbitQuotient P ↪ TorsionH1 W 3 where
  toFun := Quotient.lift (fun f => orbitClass W (tr f))
    (fun x y hxy => (orbitClass_eq_iff W (tr x) (tr y)).mpr hxy)
  inj' := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        intro he
        exact Quotient.sound ((orbitClass_eq_iff W (tr x) (tr y)).mp he)

variable {K : Type} [Field K] [NumberField K] (v₀ : FinitePrime K)
  (hInv : FisherCubicDiscriminantInvariant v₀)

include hInv in
theorem transport_of_invariants (f : TernaryCubic F)
    (ha : ternaryCubic_c4 f.coordinates = -48 * W.a₄)
    (hb : ternaryCubic_c6 f.coordinates = -864 * W.a₆) :
    Nonempty (SectionTransport W f) := by
  have ha' : ternaryCubic_c4 (baseChange ι f).coordinates = -48 * (V).a₄ := by
    rw [CubicRational.baseChange,TernaryCubic.coordinates_ofCoordinates,←ternaryCubic_c4_map,ha]
    simp [map_ofNat]
  have hb' : ternaryCubic_c6 (baseChange ι f).coordinates = -864 * (V).a₆ := by
    rw [CubicRational.baseChange,TernaryCubic.coordinates_ofCoordinates,←ternaryCubic_c6_map,hb]
    simp [map_ofNat]
  obtain ⟨g,hg⟩ := TernaryCubic.algClosed_section v₀ hInv _ _ _ (disc_ne V) ha' hb'
  refine ⟨⟨ProjGenLinGroup.mk g,?_⟩⟩
  rw [cubicProjective_smul_mk,section_baseChange]
  exact hg

/-- The cleared coefficients A*, B* are divided by 6^4, 6^6 before
forming the section.  In particular, the target has coefficients A, B. -/
theorem normalized_invariants (p : Pair K) (f : TernaryCubic K)
    (hd : ternaryCubicDiscriminant f.coordinates ≠ 0) (hp : cubicNormalizedPair f hd = p) :
    ternaryCubic_c4 f.coordinates = -48 * (shortCurve p).a₄ ∧
    ternaryCubic_c6 f.coordinates = -864 * (shortCurve p).a₆ := by
  subst p
  simp only [shortCurve,cubicNormalizedPair,(ternaryCubicExplicitInvariant_eval _).1,
    (ternaryCubicExplicitInvariant_eval _).2]
  constructor <;> ring

include hInv in
theorem transport_of_normalized (p : Pair K) (f : TernaryCubic K)
    (hd : ternaryCubicDiscriminant f.coordinates ≠ 0) (hp : cubicNormalizedPair f hd = p) :
    Nonempty (SectionTransport (shortCurve p) f) := by
  obtain ⟨ha,hb⟩ := normalized_invariants p f hd hp
  exact transport_of_invariants (shortCurve p) v₀ hInv f ha hb


def normalizedTransport (p : Pair K) (f : TernaryCubic K)
    (hp : ∃ hd : ternaryCubicDiscriminant f.coordinates ≠ 0, cubicNormalizedPair f hd = p) :
    SectionTransport (shortCurve p) f :=
  (transport_of_normalized v₀ hInv p f hp.choose hp.choose_spec).some

include hInv in
theorem normalizedStabilizer_card (f : TernaryCubic K)
    (hd : ternaryCubicDiscriminant f.coordinates ≠ 0) :
    Nat.card (stabilizer (PGL(Fin 3,K))ᵐᵒᵖ f) =
      Nat.card {P : (shortCurve (cubicNormalizedPair f hd)).toAffine.Point // 3 • P = 0} :=
  rationalStabilizer_card _ (normalizedTransport v₀ hInv _ f ⟨hd,rfl⟩)

def normalizedEmbedding (p : Pair K) (P : TernaryCubic K → Prop)
    (hp : ∀ f, P f → ∃ hd : ternaryCubicDiscriminant f.coordinates ≠ 0,
      cubicNormalizedPair f hd = p) :
    OrbitQuotient P ↪ TorsionH1 (shortCurve p) 3 :=
  embedding (shortCurve p) P (fun f => normalizedTransport v₀ hInv p f.val (hp f.val f.property))

theorem normalizedEmbedding_mk (p : Pair K) (P : TernaryCubic K → Prop)
    (hp : ∀ f, P f → ∃ hd : ternaryCubicDiscriminant f.coordinates ≠ 0,
      cubicNormalizedPair f hd = p) (x : {f // P f}) :
    normalizedEmbedding v₀ hInv p P hp (Quotient.mk _ x) =
      orbitClass (shortCurve p) (normalizedTransport v₀ hInv p x.val (hp x.val x.property)) :=
  rfl

end SelmerRank.CubicDescent
