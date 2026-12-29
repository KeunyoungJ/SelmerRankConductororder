import SelmerRank.TernaryCubicDiscriminantVanishing
import SelmerRank.PfaffianFlexTorsor
import SelmerRank.TernaryCubicLocalIntegral

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank
variable {K : Type} [Field K] [CharZero K]

abbrev CubicProjectivePoint (F : Type) [Field F] := Projectivization F (Fin 3→F)

theorem cubicFirstPoint_ne_zero (F : Type) [Field F] : (Pi.single (0:Fin 3) (1:F):Fin 3→F)≠0 := by
  intro h
  have hh := congrFun h 0
  simp at hh

def cubicFirstPoint (F : Type) [Field F] : CubicProjectivePoint F :=
  Projectivization.mk F (Pi.single 0 1) (cubicFirstPoint_ne_zero F)

def cubicGaloisCoordinateMap (σ : GaloisAut K) : (Fin 3→AlgebraicClosure K)→ₛₗ[σ.toRingHom]
    (Fin 3→AlgebraicClosure K) where
  toFun t := fun i=>σ (t i)
  map_add' t s := by funext i; exact map_add σ _ _
  map_smul' a t := by funext i; exact map_mul σ _ _

theorem cubicGaloisCoordinateMap_injective (σ : GaloisAut K) :
    Function.Injective (cubicGaloisCoordinateMap σ) := by
  intro t s h
  funext i
  exact σ.injective (congrFun h i)

def cubicGaloisProjectiveMap (σ : GaloisAut K) :
    CubicProjectivePoint (AlgebraicClosure K)→CubicProjectivePoint (AlgebraicClosure K) :=
  Projectivization.map (cubicGaloisCoordinateMap σ)
    (cubicGaloisCoordinateMap_injective σ)

theorem cubicFirstPoint_fixed (σ : GaloisAut K) :
    cubicGaloisProjectiveMap σ (cubicFirstPoint (AlgebraicClosure K))=cubicFirstPoint (AlgebraicClosure K) := by
  unfold cubicGaloisProjectiveMap cubicFirstPoint
  rw [Projectivization.map_mk]
  have h : cubicGaloisCoordinateMap σ (Pi.single 0 1)=Pi.single 0 1 := by
    funext i
    change σ ((Pi.single (0:Fin 3) 1 : Fin 3→AlgebraicClosure K) i)=_
    fin_cases i <;> simp
  exact (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨1,by rw [one_smul,h]⟩

variable {F : Type} [Field F]

def cubicCurvePoint (a : Fin 10→F) (t : Fin 3→F) : Prop :=
  MvPolynomial.eval t (ternaryCubicOfCoeffs a)=0

theorem cubicFirstPoint_on_curve (a : Fin 10→F) (ha : a 0=0) :
    cubicCurvePoint a (Pi.single 0 1) := by
  unfold cubicCurvePoint
  have h : (Pi.single (0:Fin 3) (1:F)) = ![1,0,0] := by funext i; fin_cases i <;> simp
  rw [h,ternaryCubic_eval]
  simp [ha]

theorem cubicFlexSection_eq_singleton (a : Fin 10→F) (h0 : a 0=0) (h1 : a 1=0)
    (h3 : a 3=0) (hdisc : ternaryCubicDiscriminant a≠0) :
    projectiveImage (F:=F) {t : Fin 3→F | cubicCurvePoint a t ∧ t 2=0}={cubicFirstPoint F} := by
  have h6 : a 6≠0 := fun h=>hdisc (ternaryCubicDiscriminant_zero_line a h0 h1 h3 h)
  ext p
  constructor
  · rintro ⟨t,ht,⟨hcurve,hz⟩,rfl⟩
    have ht' : t=![t 0,t 1,0] := by funext i; fin_cases i <;> simp [hz]
    have hy : t 1=0 := by
      apply (ternaryCubic_flex_section_support a h0 h1 h3 h6 (t 0) (t 1)).mp
      exact ht' ▸ hcurve
    have hx : t 0≠0 := by
      intro he
      apply ht
      funext i
      fin_cases i <;> simp [he,hy,hz]
    rw [Set.mem_singleton_iff,cubicFirstPoint,Projectivization.mk_eq_mk_iff']
    refine ⟨t 0,?_⟩
    funext i
    fin_cases i <;> simp [hy,hz]
  · rintro rfl
    exact ⟨Pi.single 0 1,cubicFirstPoint_ne_zero F,⟨cubicFirstPoint_on_curve a h0,by simp⟩,rfl⟩

theorem cubicFlexDivisor_eq_single (a : Fin 10→F) (h0 : a 0=0) (h1 : a 1=0)
    (h3 : a 3=0) (hdisc : ternaryCubicDiscriminant a≠0)
    (D : CubicProjectivePoint F→₀ℕ)
    (hD : ∀ p∈D.support,p∈projectiveImage (F:=F) {t : Fin 3→F | cubicCurvePoint a t ∧ t 2=0})
    (hdeg : D.sum (fun _ n=>n)=3) :
    D=Finsupp.single (cubicFirstPoint F) 3 := by
  let p := cubicFirstPoint F
  have hs : ∀ q∈D.support,q=p := by
    intro q hq
    have h := hD q hq
    rw [cubicFlexSection_eq_singleton a h0 h1 h3 hdisc] at h
    exact Set.mem_singleton_iff.mp h
  have he := effectiveDivisor_eq_single_of_support D p hs
  have hc : D p=3 := by
    have hh := congrArg (fun X : CubicProjectivePoint F→₀ℕ=>X.sum fun _ n=>n) he
    rw [Finsupp.sum_single_index (by rfl),hdeg] at hh
    exact hh.symm
  rw [he,hc]

def CubicFlexSet (a : Fin 10→K) {C : Type}
    (classOf : (CubicProjectivePoint (AlgebraicClosure K)→₀ℕ)→C)
    (D : CubicProjectivePoint (AlgebraicClosure K)→₀ℕ) : Set (CubicProjectivePoint (AlgebraicClosure K)) :=
  {p | p∈projectiveImage (F:=AlgebraicClosure K)
    {t | cubicCurvePoint (fun i=>algebraMap K (AlgebraicClosure K) (a i)) t} ∧
      classOf (Finsupp.single p 3)=classOf D}

theorem cubicFlexPattern_cocycle_zero (a : Fin 10→K) (h0 : a 0=0) (h1 : a 1=0)
    (h3 : a 3=0) (hdisc : ternaryCubicDiscriminant a≠0)
    (D : CubicProjectivePoint (AlgebraicClosure K)→₀ℕ)
    (hD : ∀ p∈D.support,p∈projectiveImage (F:=AlgebraicClosure K)
      {t | cubicCurvePoint (fun i=>algebraMap K (AlgebraicClosure K) (a i)) t ∧ t 2=0})
    (hdeg : D.sum (fun _ n=>n)=3)
    {C : Type} (classOf : (CubicProjectivePoint (AlgebraicClosure K)→₀ℕ)→C)
    (W : WeierstrassCurve K) (c : TorsionCocycle W 3)
    (e : GeometricTorsion W 3 ≃ CubicFlexSet a classOf D)
    (he : ∀ σ P,(e (cocycleAction c σ P)).val=cubicGaloisProjectiveMap σ (e P).val) :
    cocycleClass c=0 := by
  let L := AlgebraicClosure K
  let φ := algebraMap K L
  let a' := fun i=>φ (a i)
  let p := cubicFirstPoint L
  have ha' : ternaryCubicDiscriminant a'≠0 := by
    rw [← ternaryCubicDiscriminant_map]
    exact (map_ne_zero_iff _ φ.injective).mpr hdisc
  have hd := cubicFlexDivisor_eq_single a' (by simp [a',h0]) (by simp [a',h1])
    (by simp [a',h3]) ha' D hD hdeg
  have hp : p∈CubicFlexSet a classOf D := by
    refine ⟨⟨Pi.single 0 1,cubicFirstPoint_ne_zero L,cubicFirstPoint_on_curve a' (by simp [a',h0]),rfl⟩,?_⟩
    rw [hd]
  let P := e.symm ⟨p,hp⟩
  apply cocycleClass_zero_of_fixed c P
  intro σ
  apply e.injective
  apply Subtype.ext
  rw [he]
  have hP : e P=⟨p,hp⟩ := e.apply_symm_apply _
  rw [hP]
  exact cubicFirstPoint_fixed σ

end SelmerRank
