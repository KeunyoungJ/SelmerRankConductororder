import SelmerRank.FiniteQuadraticHom
import SelmerRank.GeometricTwoPowers

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E]
    (W : WeierstrassCurve F) (f : GaloisAut E →* GaloisAut F)

abbrev TwoTorsionGroup := killedSubgroup (GeometricPoints W) 2

variable (hfix : ∀ σ : GaloisAut E, ∀ P : TwoTorsionGroup W,
    galoisPointMap W (f σ) P.val=P.val)

/-- Restriction to a subgroup acting trivially on E[2] is an ordinary
continuous homomorphism with values in the rationalized torsion. -/
def twoCocycleRestrictedHom (hf : Continuous f) (c : TorsionCocycle W 2) :
    LocallyConstantGaloisHom E (TwoTorsionGroup W) := by
  let g : GaloisAut E →* Multiplicative (TwoTorsionGroup W) :=
    { toFun := fun σ => Multiplicative.ofAdd ⟨c.val (f σ),c.torsion _⟩
      map_one' := by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        change c.val (f 1)=0
        rw [map_one,cocycle_val_one]
      map_mul' := fun σ τ => by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        change c.val (f (σ*τ))=c.val (f σ)+c.val (f τ)
        rw [map_mul,c.cocycle,hfix σ ⟨c.val (f τ),c.torsion _⟩] }
  refine ⟨g,?_⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  exact ((c.locallyConstant.comp_continuous hf).eventually_eq σ).mono
    (fun _ h => Subtype.ext h)

include hfix in
theorem twoCocycle_finite_of_restriction [Finite (SquareClasses E)]
    [Finite (GaloisAut F ⧸ f.range)] (hf : Continuous f) :
    Finite (TorsionCocycle W 2) := by
  let M := TwoTorsionGroup W
  let Q := GaloisAut F ⧸ f.range
  let : Finite M := geometricTwoTorsion_finite W
  let : Finite (LocallyConstantGaloisHom E M) :=
    finite_locallyConstantGaloisHom (fun P => Subtype.ext P.property)
  let enc (c : TorsionCocycle W 2) : (Q → M) × LocallyConstantGaloisHom E M :=
    (fun q => ⟨c.val q.out,c.torsion _⟩,twoCocycleRestrictedHom W f hfix hf c)
  apply Finite.of_injective enc
  intro a b hab
  apply TorsionCocycle.ext
  intro σ
  let q : Q := QuotientGroup.mk σ
  have hq : (q.out : Q)=σ := Quotient.out_eq q
  have hmem := QuotientGroup.eq.mp hq
  obtain ⟨τ,hτ⟩ := hmem
  have he : σ=q.out*f τ := by rw [hτ,mul_inv_cancel_left]
  have hrep := congrArg Subtype.val (congrFun (congrArg Prod.fst hab) q)
  have hres := congrArg (fun g : LocallyConstantGaloisHom E M =>
    (Multiplicative.toAdd (g.1 τ)).val) (congrArg Prod.snd hab)
  change a.val q.out=b.val q.out at hrep
  change a.val (f τ)=b.val (f τ) at hres
  rw [he,a.cocycle,b.cocycle,hrep,hres]

include hfix in
theorem twoH1_finite_of_restriction [Finite (SquareClasses E)]
    [Finite (GaloisAut F ⧸ f.range)] (hf : Continuous f) :
    Finite (TorsionH1 W 2) := by
  let : Finite (TorsionCocycle W 2) := twoCocycle_finite_of_restriction W f hfix hf
  infer_instance

end SelmerRank
