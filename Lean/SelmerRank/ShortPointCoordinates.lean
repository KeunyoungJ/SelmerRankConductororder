import SelmerRank.ShortDivisionPolynomials

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF]

omit [CharZero F] in
theorem shortPoint_equation (x y : F) (h : W.toAffine.Nonsingular x y) :
    y^2=shortRhs W x := by
  have he := (Affine.equation_iff _ _).mp h.1
  simpa [W.a₁_of_isShortNF,W.a₂_of_isShortNF,W.a₃_of_isShortNF,shortRhs] using he

omit [CharZero F] in
theorem shortPoint_negY (x y : F) : W.toAffine.negY x y= -y := by
  simp [Affine.negY]

omit [CharZero F] in
theorem shortPoint_addX (x u l : F) : W.toAffine.addX x u l=l^2-x-u := by
  simp [Affine.addX]

omit [CharZero F] in
theorem shortPoint_addY (x u y l : F) : W.toAffine.addY x u y l=l*(x-(l^2-x-u))-y := by
  rw [Affine.addY,shortPoint_negY,Affine.negAddY,shortPoint_addX]
  ring

theorem shortPoint_tangent_slope (x y : F) (hy : y≠0) :
    W.toAffine.slope x x y y=shortTangentNumerator W x/(2*y) := by
  have hne : y≠W.toAffine.negY x y := by
    rw [shortPoint_negY]
    intro h
    apply hy
    linear_combination h/2
  rw [Affine.slope_of_Y_ne rfl hne]
  simp [shortTangentNumerator]
  rw [show y+y=2*y by ring]

theorem shortPoint_double_formula (x y : F) (hxy : W.toAffine.Nonsingular x y) (hy : y≠0) :
    let l := shortTangentNumerator W x/(2*y)
    let u := l^2-2*x
    let v := l*(x-u)-y
    ∃ h' : W.toAffine.Nonsingular u v,
      2 • (Affine.Point.some x y hxy)=Affine.Point.some u v h' := by
  dsimp only
  have hne : y≠W.toAffine.negY x y := by
    rw [shortPoint_negY]
    intro h
    exact hy (by linear_combination h/2)
  have hh := Affine.nonsingular_add hxy hxy (fun h => hne h.2)
  rw [shortPoint_tangent_slope W x y hy,shortPoint_addX,shortPoint_addY] at hh
  rw [show (shortTangentNumerator W x/(2*y))^2-x-x=
    (shortTangentNumerator W x/(2*y))^2-2*x by ring] at hh
  refine ⟨hh,?_⟩
  rw [two_nsmul,Affine.Point.add_self_of_Y_ne hne]
  apply Affine.Point.some.injEq .. |>.mpr
  constructor
  · rw [shortPoint_tangent_slope W x y hy,shortPoint_addX]
    ring
  · rw [shortPoint_tangent_slope W x y hy,shortPoint_addY]
    ring

omit [CharZero F] in
theorem shortPoint_add_formula (x y u v : F) (hxy : W.toAffine.Nonsingular x y)
    (huv : W.toAffine.Nonsingular u v) (hxu : x≠u) :
    let l := (y-v)/(x-u)
    let z := l^2-x-u
    let w := l*(x-z)-y
    ∃ h' : W.toAffine.Nonsingular z w,
      (Affine.Point.some x y hxy)+(Affine.Point.some u v huv)=Affine.Point.some z w h' := by
  dsimp only
  have hh := Affine.nonsingular_add hxy huv (fun h=>hxu h.1)
  rw [Affine.slope_of_X_ne hxu,shortPoint_addX,shortPoint_addY] at hh
  refine ⟨hh,?_⟩
  rw [Affine.Point.add_of_X_ne hxu]
  apply Affine.Point.some.injEq .. |>.mpr
  rw [Affine.slope_of_X_ne hxu,shortPoint_addX,shortPoint_addY]
  exact ⟨rfl,rfl⟩

theorem shortPoint_double_xdiff (x y : F) (hxy : W.toAffine.Nonsingular x y) (hy : y≠0) :
    let l := shortTangentNumerator W x/(2*y)
    let u := l^2-2*x
    u-x= -shortPsi3 W x/(4*shortRhs W x) := by
  dsimp only
  have he := shortPoint_equation W x y hxy
  rw [← he]
  unfold shortPsi3
  rw [← he]
  field_simp [hy]
  ring

end SelmerRank
