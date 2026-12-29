import SelmerRank.PfaffianHyperplaneDivisor
import SelmerRank.CocycleFixedPoint

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank
variable {K : Type} [Field K]

def projectiveGaloisCoordinateMap (σ : GaloisAut K) :
    PfaffianCoordinates (AlgebraicClosure K) →ₛₗ[σ.toRingHom]
      PfaffianCoordinates (AlgebraicClosure K) where
  toFun t := fun i=>σ (t i)
  map_add' t s := by funext i; exact map_add σ _ _
  map_smul' a t := by funext i; exact map_mul σ _ _

theorem projectiveGaloisCoordinateMap_injective (σ : GaloisAut K) :
    Function.Injective (projectiveGaloisCoordinateMap σ) := by
  intro t s h
  funext i
  exact σ.injective (congrFun h i)

def pfaffianGaloisProjectiveMap (σ : GaloisAut K) :
    PfaffianProjectivePoint (AlgebraicClosure K) → PfaffianProjectivePoint (AlgebraicClosure K) :=
  Projectivization.map (projectiveGaloisCoordinateMap σ) (projectiveGaloisCoordinateMap_injective σ)

theorem pfaffianCoordinatePoint_fixed (σ : GaloisAut K) :
    pfaffianGaloisProjectiveMap σ (pfaffianCoordinatePoint (AlgebraicClosure K))=
      pfaffianCoordinatePoint (AlgebraicClosure K) := by
  unfold pfaffianGaloisProjectiveMap pfaffianCoordinatePoint
  rw [Projectivization.map_mk]
  have h : projectiveGaloisCoordinateMap σ (Pi.single 0 1)=Pi.single 0 1 := by
    funext i
    change σ ((Pi.single (0:Fin 5) 1 : PfaffianCoordinates (AlgebraicClosure K)) i)=_
    fin_cases i <;> simp
  exact (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨1,by rw [one_smul,h]⟩

/-- The geometric flex set defined by the projective points of the
actual Pfaffian equations and the degree-five hyperplane divisor
class. The Picard class map is the one supplied by the covering. -/
def PfaffianFlexSet (A : AlternatingFive K) {C : Type}
    (classOf : (PfaffianProjectivePoint (AlgebraicClosure K) →₀ ℕ) → C)
    (D : PfaffianProjectivePoint (AlgebraicClosure K) →₀ ℕ) :
    Set (PfaffianProjectivePoint (AlgebraicClosure K)) :=
  {p | p∈projectiveImage (F:=AlgebraicClosure K)
    {t | pfaffianCurvePoint (A.map (algebraMap K (AlgebraicClosure K))) t} ∧
    classOf (Finsupp.single p 5)=classOf D}

/-- With the covering's equivariant identification of the flex torsor,
the last coordinate pattern represents the identity cohomology class.
The divisor support and degree are the geometric hyperplane inputs. -/
theorem lastPfaffianPattern_cocycle_zero [CharZero K] (A : AlternatingFive K)
    (h : LastPfaffianPattern A)
    (hf : PfaffianFiniteHyperplaneIntersections (A.map (algebraMap K (AlgebraicClosure K))))
    (hi : PfaffianInfiniteCurve (A.map (algebraMap K (AlgebraicClosure K))))
    (D : PfaffianProjectivePoint (AlgebraicClosure K) →₀ ℕ)
    (hD : ∀ q∈D.support, q∈projectiveImage (F:=AlgebraicClosure K)
      {t | pfaffianCurvePoint (A.map (algebraMap K (AlgebraicClosure K))) t ∧ t 4=0})
    (hdeg : D.sum (fun _ n=>n)=5)
    {C : Type} (classOf : (PfaffianProjectivePoint (AlgebraicClosure K) →₀ ℕ) → C)
    (W : WeierstrassCurve K) (c : TorsionCocycle W 5)
    (e : GeometricTorsion W 5 ≃ PfaffianFlexSet A classOf D)
    (he : ∀ σ P, (e (cocycleAction c σ P)).val=pfaffianGaloisProjectiveMap σ (e P).val) :
    cocycleClass c=0 := by
  let L := AlgebraicClosure K
  let φ := algebraMap K L
  let p := pfaffianCoordinatePoint L
  have hd := lastPfaffianHyperplaneDivisor_eq_single A φ h hf hi D hD hdeg
  have hp : p∈PfaffianFlexSet A classOf D := by
    refine ⟨⟨Pi.single 0 1,pfaffianSingle_ne_zero 0,
      lastPfaffianPattern_point (A.map φ) (h.map φ),rfl⟩,?_⟩
    rw [hd]
  let P := e.symm ⟨p,hp⟩
  apply cocycleClass_zero_of_fixed c P
  intro σ
  apply e.injective
  apply Subtype.ext
  rw [he]
  have heP : e P=⟨p,hp⟩ := e.apply_symm_apply _
  rw [heP]
  exact pfaffianCoordinatePoint_fixed σ

end SelmerRank
