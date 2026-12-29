import SelmerRank.PrimaryFiniteLayers
import SelmerRank.RationalTwoTorsion
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic

set_option autoImplicit false
noncomputable section
open WeierstrassCurve Polynomial
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (p : Pair K)

def twoTorsionCubic : K[X] := X^3+C p.val.1*X+C p.val.2

theorem twoTorsionCubic_degree : (twoTorsionCubic p).natDegree = 3 := by
  simpa [twoTorsionCubic] using
    (natDegree_cubic (b:=0) (c:=p.val.1) (d:=p.val.2) (one_ne_zero : (1:K) ≠ 0))

theorem twoTorsionCubic_separable : (twoTorsionCubic p).Separable := by
  rw [separable_def]
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K) (twoTorsionCubic p) _).mpr
  intro x
  by_contra! hh
  obtain ⟨h₁,h₂⟩ := hh
  let A := algebraMap K (AlgebraicClosure K) p.val.1
  let B := algebraMap K (AlgebraicClosure K) p.val.2
  have h₁' : x^3+A*x+B=0 := by simpa [twoTorsionCubic,A,B] using h₁
  have h₂' : 3*x^2+A=0 := by
    norm_num [twoTorsionCubic,derivative_add,derivative_mul,derivative_X_pow,A] at h₂ ⊢
    rw [show algebraMap K (AlgebraicClosure K) (3:K)=3 from map_ofNat _ 3] at h₂
    exact h₂
  have hA : A= -3*x^2 := by linear_combination h₂'
  have hB : B=2*x^3 := by linear_combination h₁' - x*h₂'
  have hn : 4*A^3+27*B^2 ≠ 0 := by
    change 4*(algebraMap K (AlgebraicClosure K) p.val.1)^3+
      27*(algebraMap K (AlgebraicClosure K) p.val.2)^2 ≠ 0
    have he := (map_ne_zero_iff (algebraMap K (AlgebraicClosure K))
      (algebraMap K (AlgebraicClosure K)).injective).mpr p.property
    norm_num [map_add,map_mul,map_pow] at he ⊢
    exact he
  apply hn
  rw [hA,hB]
  ring

def twoTorsionRootPoint (x : (twoTorsionCubic p).rootSet (AlgebraicClosure K)) :
    GeometricTorsion (shortCurve p) 2 := by
  let W := shortCurve p
  let : (W⁄(AlgebraicClosure K)).IsElliptic := by
    change (W.map (algebraMap K (AlgebraicClosure K))).IsElliptic
    infer_instance
  have hx := aeval_eq_zero_of_mem_rootSet x.property
  have he : (W⁄(AlgebraicClosure K)).toAffine.Equation x.val 0 := by
    apply (Affine.equation_iff _ _).mpr
    simp [W,shortCurve]
    simpa [twoTorsionCubic,add_assoc] using hx.symm
  let hn := Affine.equation_iff_nonsingular.mp he
  refine ⟨Affine.Point.some x.val 0 hn,?_⟩
  rw [two_nsmul,← neg_eq_iff_add_eq_zero]
  rw [Affine.Point.neg_some,Affine.Point.some.injEq]
  simp [Affine.negY,shortCurve]

def twoTorsionRootOption : Option ((twoTorsionCubic p).rootSet (AlgebraicClosure K)) →
    GeometricTorsion (shortCurve p) 2
  | none => torsionZero _ _
  | some x => twoTorsionRootPoint p x

theorem twoTorsionRootOption_injective : Function.Injective (twoTorsionRootOption p) := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · have hh := congrArg Subtype.val hab
    change Affine.Point.zero = Affine.Point.some _ _ _ at hh
    cases hh
  · have hh := congrArg Subtype.val hab
    change Affine.Point.some _ _ _ = Affine.Point.zero at hh
    cases hh
  · congr 1
    apply Subtype.ext
    have hh := congrArg Subtype.val hab
    exact (Affine.Point.some.inj hh).1

theorem actualGeometricTwoTorsion_card (hG : GeometricMultiplicationInput K) (E : IsoClass K) :
    Nat.card (GeometricTorsion (shortCurve E.out) 2) = 4 := by
  let := (hG E 2 (by decide)).2.1
  have h₁ := (hG E 2 (by decide)).2.2
  have h₂ := Nat.card_le_card_of_injective _ (twoTorsionRootOption_injective E.out)
  have hcard : Nat.card ((twoTorsionCubic E.out).rootSet (AlgebraicClosure K)) = 3 := by
    rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree (twoTorsionCubic_separable E.out)
      (IsAlgClosed.splits ( _ : (AlgebraicClosure K)[X])),twoTorsionCubic_degree]
  rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card,hcard] at h₂
  omega

/-- The surjectivity of multiplication by two gives all sixteen points of E[4]. -/
theorem actualGeometricFourTorsion_card (hG : GeometricMultiplicationInput K) (E : IsoClass K) :
    Nat.card (GeometricTorsion (shortCurve E.out) 4) = 16 := by
  let G := GeometricPoints (shortCurve E.out)
  let f := primaryLayerDown (G:=G) 2 1
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨y,hy⟩ := (hG E 2 (by decide)).1 x.val
    refine ⟨⟨y,?_⟩,Subtype.ext hy⟩
    change (2^(1+1):ℕ) • y = 0
    rw [pow_succ',mul_nsmul,hy]
    exact x.property
  have he := AddSubgroup.card_ker_mul_card_of_surjective hs
  rw [Nat.card_congr (primaryLayerKernelEquiv (G:=G) 2 1)] at he
  change Nat.card (GeometricTorsion (shortCurve E.out) 2) *
    Nat.card (GeometricTorsion (shortCurve E.out) 2) =
      Nat.card (GeometricTorsion (shortCurve E.out) 4) at he
  rw [actualGeometricTwoTorsion_card hG E] at he
  exact he.symm

end SelmerRank
