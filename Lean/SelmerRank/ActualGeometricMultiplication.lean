import SelmerRank.GeometricMultiplicationProducts

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem actualGeometricMultiplication_products (E : IsoClass K) (a b c : ℕ) :
    multiplicationKernelData (GeometricPoints (shortCurve E.out)) (2^a*3^b*5^c) := by
  let W := (shortCurve E.out)⁄(AlgebraicClosure K)
  let : W.IsShortNF := ⟨by simp [W,shortCurve,WeierstrassCurve.baseChange,WeierstrassCurve.map],
    by simp [W,shortCurve,WeierstrassCurve.baseChange,WeierstrassCurve.map],
    by simp [W,shortCurve,WeierstrassCurve.baseChange,WeierstrassCurve.map]⟩
  let : W.IsElliptic := by
    change ((shortCurve E.out).map (algebraMap K (AlgebraicClosure K))).IsElliptic
    infer_instance
  exact shortGeometricMultiplication_products W a b c

theorem actualGeometricMultiplication_small (E : IsoClass K) (m : ℕ) (hm : 0<m) (h5 : m≤5) :
    multiplicationKernelData (GeometricPoints (shortCurve E.out)) m := by
  interval_cases m
  · exact actualGeometricMultiplication_products E 0 0 0
  · exact actualGeometricMultiplication_products E 1 0 0
  · exact actualGeometricMultiplication_products E 0 1 0
  · exact actualGeometricMultiplication_products E 2 0 0
  · exact actualGeometricMultiplication_products E 0 0 1

theorem actualGeometricMultiplication_primePower (E : IsoClass K) (p : ℕ) [Fact p.Prime]
    (hp : p≤5) (a : ℕ) :
    multiplicationKernelData (GeometricPoints (shortCurve E.out)) (p^a) :=
  multiplicationKernelData_pow (actualGeometricMultiplication_small E p (Fact.out : p.Prime).pos hp) a

theorem actualDivisionPoint_small (E : IsoClass K) (m : ℕ) (hm : 0<m) (h5 : m≤5) :
    DivisionPointInput (shortCurve E.out) m :=
  fun P=>(actualGeometricMultiplication_small E m hm h5).1 (rationalPointMap _ P)

theorem actualDivisionPoint_primePower (E : IsoClass K) (p : ℕ) [Fact p.Prime] (hp : p≤5) (a : ℕ) :
    DivisionPointInput (shortCurve E.out) (p^a) :=
  fun P=>(actualGeometricMultiplication_primePower E p hp a).1 (rationalPointMap _ P)

end SelmerRank
