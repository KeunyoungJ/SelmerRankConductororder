import SelmerRank.CubicKummer
import SelmerRank.CubicRestriction

/-! Descent of the actual cubic from a split projective cocycle.
All splittings below are statements about continuous cocycles with the
usual action on projective matrix entries. No global Hasse principle
for PGL₃ is assumed here. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
noncomputable section

open Matrix MulOpposite MulAction WeierstrassCurve
open scoped Classical MatrixGroups NumberField

namespace SelmerRank.CubicDescent
open CubicFlex
open CubicRational (baseChange baseChange_smul gal)

variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
  [W.IsShortNF] [W.IsElliptic]
local notation "Ω" => AlgebraicClosure F
local notation "ι" => algebraMap F Ω
local notation "V" => W⁄Ω
local notation "G" => PGL(Fin 3,Ω)

def projectiveCocycle (c : TorsionCocycle W 3) (σ : GaloisAut F) : G :=
  rho V ⟨c.val σ,c.torsion σ⟩

theorem projectiveCocycle_lc (c : TorsionCocycle W 3) :
    IsLocallyConstant (projectiveCocycle W c) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  exact (c.locallyConstant.eventually_eq σ).mono fun τ he =>
    congrArg (rho V) (Subtype.ext he)

theorem projectiveCocycle_mul (c : TorsionCocycle W 3) (σ τ : GaloisAut F) :
    projectiveCocycle W c (σ*τ) =
      projectiveCocycle W c σ * gal σ (projectiveCocycle W c τ) := by
  unfold projectiveCocycle
  rw [rho_galois,←rho_add]
  exact congrArg (rho V) (Subtype.ext (c.cocycle σ τ))

def Split (c : TorsionCocycle W 3) : Prop :=
  ∃ g : G, ∀ σ : GaloisAut F, g⁻¹ * gal σ g = projectiveCocycle W c σ

theorem split_of_class_eq {a b : TorsionCocycle W 3}
    (hab : cocycleClass a = cocycleClass b) (hb : Split W b) : Split W a := by
  obtain ⟨P,hP,hc⟩ := Quotient.exact hab
  obtain ⟨g,hg⟩ := hb
  let X := rho V ⟨P,hP⟩
  refine ⟨g*X,fun σ => ?_⟩
  have he : X * projectiveCocycle W a σ = projectiveCocycle W b σ * gal σ X := by
    unfold X projectiveCocycle
    rw [rho_galois,←rho_add,←rho_add]
    apply congrArg (rho V)
    apply Subtype.ext
    change P + a.val σ = b.val σ + galoisPointMap W σ P
    rw [hc σ,coboundary]
    abel
  calc
    _ = X⁻¹ * ((g⁻¹ * gal σ g) * gal σ X) := by rw [map_mul]; group
    _ = _ := by rw [hg,←he,inv_mul_cancel_left]

theorem split_iff_class_eq {a b : TorsionCocycle W 3}
    (hab : cocycleClass a = cocycleClass b) : Split W a ↔ Split W b :=
  ⟨split_of_class_eq W hab.symm,split_of_class_eq W hab⟩

theorem fixed_cubic (x : TernaryCubic Ω)
    (hx : ∀ σ : GaloisAut F, baseChange σ.toRingHom x = x) :
    ∃ f : TernaryCubic F, baseChange ι f = x := by
  have hc (i : Fin 10) : ∃ a : F, ι a = x.coordinates i := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have h := congrArg (fun y : TernaryCubic Ω => y.coordinates i) (hx σ)
    simpa [CubicRational.baseChange,TernaryCubic.coordinates_ofCoordinates] using h
  choose a ha using hc
  refine ⟨TernaryCubic.ofCoordinates a,?_⟩
  rw [CubicRational.baseChange,TernaryCubic.coordinates_ofCoordinates,funext ha,
    TernaryCubic.ofCoordinates_coordinates]

theorem split_descends (c : TorsionCocycle W 3) (g : G)
    (hg : ∀ σ : GaloisAut F, g⁻¹ * gal σ g = projectiveCocycle W c σ) :
    ∃ f : TernaryCubic F, op g • baseChange ι f = sectionModel (V).a₄ (V).a₆ := by
  let r := sectionModel (V).a₄ (V).a₆
  let x := op g⁻¹ • r
  have hr (σ : GaloisAut F) : baseChange σ.toRingHom r = r := by
    dsimp [r]
    rw [section_baseChange]
    exact congrArg₂ sectionModel (σ.commutes W.a₄) (σ.commutes W.a₆)
  have hx (σ : GaloisAut F) : baseChange σ.toRingHom x = x := by
    have he : gal σ g = g * projectiveCocycle W c σ := inv_mul_eq_iff_eq_mul.mp (hg σ)
    have hs : op (projectiveCocycle W c σ) • r = r := rho_stabilizes V _
    dsimp only [x]
    rw [baseChange_smul,hr]
    change op (gal σ (g⁻¹)) • r = op g⁻¹ • r
    rw [map_inv,he,_root_.mul_inv_rev,op_mul,mul_smul,op_inv (projectiveCocycle W c σ),
      inv_smul_eq_iff.mpr hs.symm]
  obtain ⟨f,hf⟩ := fixed_cubic x hx
  refine ⟨f,?_⟩
  rw [hf]
  dsimp only [x]
  rw [op_inv,smul_inv_smul]

theorem image_iff_split (c : TorsionCocycle W 3) :
    (∃ (f : TernaryCubic F) (t : SectionTransport W f), orbitClass W t = cocycleClass c) ↔
      Split W c := by
  constructor
  · rintro ⟨f,t,ht⟩
    exact split_of_class_eq W (b:=cocycle W t) ht.symm ⟨t.g,fun σ => (rho_cocycle W t σ).symm⟩
  · rintro ⟨g,hg⟩
    obtain ⟨f,hf⟩ := split_descends W c g hg
    let t : SectionTransport W f := ⟨g,hf.trans (section_baseChange ι _ _).symm⟩
    exact ⟨f,t,orbitClass_eq_of_transport W t c g hf hg⟩

/-- Restricting to a Kummer class makes the projective cocycle a coboundary. -/
theorem local_split {M : Type} [Field M] [Algebra F M] [CharZero M]
    (i : Ω →ₐ[F] AlgebraicClosure M) (c : TorsionCocycle W 3)
    (hc : localKummerImage W i (cocycleClass c)) :
    ∃ g : PGL(Fin 3,AlgebraicClosure M), ∀ σ : GaloisAut M,
      g⁻¹ * gal σ g =
        ProjGenLinGroup.map i.toRingHom (projectiveCocycle W c (restriction i σ)) := by
  let d := CubicKummer.division (W⁄M)
  rw [localImage_iff_fieldRestrict_zero,fieldRestrictH1_raise,
    ←kummer_range_iff (W⁄M) d,fieldRestrictH1_class] at hc
  obtain ⟨P,hP⟩ := hc
  let t := CubicKummer.pointTransport (W⁄M) P
  have hs : Split (W⁄M) (fieldRestrictCocycle W i 3 c) :=
    (image_iff_split _ _).mp ⟨_,t,(CubicKummer.orbitClass_point _ P t d).trans hP⟩
  obtain ⟨g,hg⟩ := hs
  refine ⟨g,fun σ => ?_⟩
  rw [hg,projectiveCocycle,projectiveCocycle,rho_restriction]
  rfl

section Global
open NumberField
variable {K : Type} [Field K] [NumberField K]
local notation "L" => AlgebraicClosure K

def SplitAt {M : Type} [Field M] [Algebra K M]
    (i : L →ₐ[K] AlgebraicClosure M) (a : GaloisAut K → PGL(Fin 3,L)) : Prop :=
  ∃ g : PGL(Fin 3,AlgebraicClosure M), ∀ σ : GaloisAut M,
    g⁻¹ * gal σ g = ProjGenLinGroup.map i.toRingHom (a (restriction i σ))

def LocallySplit (a : GaloisAut K → PGL(Fin 3,L)) : Prop :=
  (∀ v : FinitePrime K, SplitAt (finitePlaceEmbedding v) a) ∧
  (∀ v : InfinitePlace K, SplitAt (infinitePlaceEmbedding v) a)

theorem locallySplit_of_selmer (p : Pair K) (c : TorsionCocycle (shortCurve p) 3)
    (hc : cocycleClass c ∈ selmerSubgroup (shortCurve p) 3) :
    LocallySplit (projectiveCocycle (shortCurve p) c) := by
  constructor
  · intro v
    let : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
    exact local_split _ (finitePlaceEmbedding v) c (hc.1 v)
  · intro v
    let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
    exact local_split _ (infinitePlaceEmbedding v) c (hc.2 v)


theorem normalized_of_transport (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (p : Pair K) {f : TernaryCubic K} (t : SectionTransport (shortCurve p) f) :
    ∃ hd : ternaryCubicDiscriminant f.coordinates ≠ 0, cubicNormalizedPair f hd = p := by
  obtain ⟨ha,hb⟩ := CubicKummer.invariants_of_transport _ v₀ hInv t
  change ternaryCubic_c4 f.coordinates = -48 * p.val.1 at ha
  change ternaryCubic_c6 f.coordinates = -864 * p.val.2 at hb
  have hd : ternaryCubicDiscriminant f.coordinates ≠ 0 := by
    rw [ternaryCubic_discriminant_invariants,ha,hb]
    intro hz
    apply p.property
    linear_combination hz / 221184
  refine ⟨hd,Subtype.ext ?_⟩
  simp only [cubicNormalizedPair,(ternaryCubicExplicitInvariant_eval _).1,
    (ternaryCubicExplicitInvariant_eval _).2,ha,hb]
  exact Prod.ext (by ring) (by ring)

theorem hasPoint_of_restriction {M : Type} [Field M] [Algebra K M] [CharZero M]
    (i : L →ₐ[K] AlgebraicClosure M) (p : Pair K)
    {f : TernaryCubic K} (t : SectionTransport (shortCurve p) f)
    (hc : localKummerImage (shortCurve p) i (orbitClass (shortCurve p) t)) :
    (baseChange (algebraMap K M) f).HasPoint := by
  let d := CubicKummer.division ((shortCurve p)⁄M)
  exact CubicKummer.hasPoint_of_orbitClass_mem _ (baseTransport _ t i) d
    ((localKummerImage_iff _ t i d).mp hc)

/-- For an actual Selmer cocycle, the only remaining condition for a
soluble representative in the normalized invariant fiber is global splitting. -/
theorem soluble_image_iff_split (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (p : Pair K) (c : TorsionCocycle (shortCurve p) 3)
    (hc : cocycleClass c ∈ selmerSubgroup (shortCurve p) 3) :
    (∃ (f : TernaryCubic K) (t : SectionTransport (shortCurve p) f)
      (hd : ternaryCubicDiscriminant f.coordinates ≠ 0),
      cubicNormalizedPair f hd = p ∧ (∀ v, (cubicAdelicModel f v).HasPoint) ∧
      (∀ v : InfinitePlace K, (baseChange (algebraMap K v.Completion) f).HasPoint) ∧
      orbitClass (shortCurve p) t = cocycleClass c) ↔ Split (shortCurve p) c := by
  rw [←image_iff_split]
  constructor
  · rintro ⟨f,t,_,_,_,_,he⟩
    exact ⟨f,t,he⟩
  · rintro ⟨f,t,he⟩
    obtain ⟨hd,hp⟩ := normalized_of_transport v₀ hInv p t
    rw [←he] at hc
    refine ⟨f,t,hd,hp,?_,?_,he⟩
    · intro v
      let : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
      exact hasPoint_of_restriction (finitePlaceEmbedding v) p t (hc.1 v)
    · intro v
      let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
      exact hasPoint_of_restriction (infinitePlaceEmbedding v) p t (hc.2 v)


end Global
end SelmerRank.CubicDescent

