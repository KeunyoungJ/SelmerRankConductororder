import SelmerRank.QuadraticCharacterClasses
import Mathlib.LinearAlgebra.Dimension.DivisionRing

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace SelmerRank

variable {F : Type} [Field F] [CharZero F]
variable {M : Type} [AddCommGroup M]

abbrev LocallyConstantGaloisHom (F M : Type) [Field F] [AddCommGroup M] :=
  {f : GaloisAut F →* Multiplicative M // IsLocallyConstant (fun σ => Multiplicative.toAdd (f σ))}

/-- Continuous homomorphisms into a finite group killed by two are
finite in number whenever the square-class group of the field is finite. -/
theorem finite_locallyConstantGaloisHom [Finite (SquareClasses F)] [Finite M]
    (hm : ∀ x : M, 2 • x=0) :
    Finite (LocallyConstantGaloisHom F M) := by
  let : Module (ZMod 2) M := AddCommGroup.zmodModule hm
  let b := Module.Basis.ofVectorSpace (ZMod 2) M
  let I := Module.Basis.ofVectorSpaceIndex (ZMod 2) M
  let : Finite I := Finite.of_injective b b.linearIndependent.injective
  let φ (i : I) : M →ₗ[ZMod 2] ZMod 2 := b.coord i
  let proj (i : I) : Multiplicative M →* Multiplicative (ZMod 2) :=
    (φ i).toAddMonoidHom.toMultiplicative
  let enc (f : LocallyConstantGaloisHom F M) (i : I) : ContinuousQuadraticCharacter F :=
    ⟨(proj i).comp f.1,f.2.comp (φ i)⟩
  let : Finite (ContinuousQuadraticCharacter F) := finite_quadraticCharacters
  apply Finite.of_injective enc
  intro f g h
  apply Subtype.ext
  ext σ
  apply Multiplicative.toAdd.injective
  apply b.repr.injective
  ext i
  have he := congrArg (fun q : ContinuousQuadraticCharacter F => Multiplicative.toAdd (q.1 σ))
    (congrFun h i)
  exact he

end SelmerRank
