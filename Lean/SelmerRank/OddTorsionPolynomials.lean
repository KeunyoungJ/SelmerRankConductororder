import SelmerRank.RationalTwoTorsion

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
variable {R : Type} [CommRing R]

def torsionF2 (A B x : R) : R := x^3+A*x+B
def torsionF3 (A B x : R) : R := 3*x^4+6*A*x^2+12*B*x-A^2
def torsionF5 (A B x : R) : R :=
  32*(torsionF2 A B x)^2*(x^6+5*A*x^4+20*B*x^3-5*A^2*x^2-4*A*B*x-8*B^2-A^3)-
    (torsionF3 A B x)^3

theorem torsionF3_scale (u A B x : R) :
    torsionF3 (u^4*A) (u^6*B) (u^2*x) = u^8*torsionF3 A B x := by unfold torsionF3; ring

theorem torsionF5_scale (u A B x : R) :
    torsionF5 (u^4*A) (u^6*B) (u^2*x) = u^24*torsionF5 A B x := by unfold torsionF5 torsionF3 torsionF2; ring

theorem torsionF5_rewrite (A B x : R) :
    torsionF5 A B x = 32*(torsionF2 A B x)^2*((3*x^2+A)*torsionF3 A B x-8*(torsionF2 A B x)^2) -
      (torsionF3 A B x)^3 := by unfold torsionF5 torsionF3 torsionF2; ring

variable {K : Type} [Field K] [NumberField K] (p : Pair K)

omit [NumberField K] in
private theorem oddTorsion_y_ne (x y : K) (hxy : (shortCurve p).toAffine.Nonsingular x y)
    {n : ℕ} (hn : n = 3 ∨ n = 5) (h : n • (Affine.Point.some x y hxy : (shortCurve p).toAffine.Point) = 0) :
    y ≠ 0 := by
  intro hy
  let P : (shortCurve p).toAffine.Point := .some x y hxy
  have he : P+P=0 := Affine.Point.add_self_of_Y_eq (by simp [Affine.negY,shortCurve,hy])
  have h2 : 2 • P = 0 := by simpa [two_nsmul] using he
  have hp : P = 0 := by
    rcases hn with rfl|rfl
    · have hh : 3 • P = 2 • P+P := by rw [show (3:ℕ)=2+1 by decide,add_nsmul,one_nsmul]
      rw [hh,h2,zero_add] at h
      exact h
    · have hh : 5 • P = 2 • P+2 • P+P := by rw [show (5:ℕ)=2+2+1 by decide,add_nsmul,add_nsmul,one_nsmul]
      rw [hh,h2,zero_add,zero_add] at h
      exact h
  exact Affine.Point.some_ne_zero hxy hp

theorem rationalThreeTorsion_has_root (P : (shortCurve p).toAffine.Point) (hP : P ≠ 0)
    (h : 3 • P = 0) : ∃ x : K, torsionF3 p.val.1 p.val.2 x = 0 := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hxy =>
    let W := (shortCurve p).toAffine
    let P : W.Point := .some x y hxy
    have hy := oddTorsion_y_ne p x y hxy (Or.inl rfl) h
    have hneg : y ≠ W.negY x y := by
      change y ≠ -y-0*x-0
      intro he
      exact hy (by linear_combination (1/2:K)*he)
    have h2 : P+P = -P := by
      apply eq_neg_of_add_eq_zero_left
      change 3 • P = 0 at h
      rw [show (3:ℕ)=2+1 by decide,add_nsmul,two_nsmul,one_nsmul] at h
      exact h
    change Affine.Point.some x y hxy+Affine.Point.some x y hxy = -Affine.Point.some x y hxy at h2
    rw [Affine.Point.add_of_Y_ne hneg,Affine.Point.neg_some,Affine.Point.some.injEq] at h2
    have hX := h2.1
    rw [Affine.slope_of_Y_ne rfl hneg] at hX
    change ((3*x^2+2*0*x+p.val.1-0*y)/(y-(-y-0*x-0)))^2+0*_ -0-x-x=x at hX
    simp only [mul_zero,zero_mul,add_zero,sub_zero,sub_neg_eq_add] at hX
    have hY : y^2=x^3+p.val.1*x+p.val.2 := by simpa [shortCurve] using (Affine.equation_iff _ _).mp hxy.1
    have hy' : y+y ≠ 0 := by intro hz; apply hy; linear_combination (1/2:K)*hz
    field_simp [hy'] at hX
    refine ⟨x,?_⟩
    unfold torsionF3
    linear_combination -hX-12*x*hY

theorem rationalFiveTorsion_has_root (P : (shortCurve p).toAffine.Point) (hP : P ≠ 0)
    (h : 5 • P = 0) : ∃ x : K, torsionF5 p.val.1 p.val.2 x = 0 := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hxy =>
    let W := (shortCurve p).toAffine
    let P : W.Point := .some x y hxy
    change 5 • P = 0 at h
    have hy := oddTorsion_y_ne p x y hxy (Or.inr rfl) h
    have hneg : y ≠ W.negY x y := by
      change y ≠ -y-0*x-0
      intro he
      exact hy (by linear_combination (1/2:K)*he)
    let L := W.slope x x y y
    let X := W.addX x x L
    let Y := W.addY x x y L
    let hXY : W.Nonsingular X Y := Affine.nonsingular_add hxy hxy (fun hh => hneg hh.2)
    have h2P : P+P = Affine.Point.some X Y hXY := Affine.Point.add_of_Y_ne hneg
    have hL : L=(3*x^2+p.val.1)/(2*y) := by
      unfold L
      rw [Affine.slope_of_Y_ne rfl hneg]
      change (3*x^2+2*0*x+p.val.1-0*y)/(y-(-y-0*x-0))=_
      congr 1 <;> ring
    have hX : X=L^2-2*x := by
      change L^2+0*L-0-x-x=_
      ring
    have hY : Y=-L*(X-x)-y := by
      change -(L*(X-x)+y)-0*X-0=_
      ring
    have hcurve : y^2=x^3+p.val.1*x+p.val.2 := by simpa [shortCurve] using (Affine.equation_iff _ _).mp hxy.1
    have hcurve₂ : Y^2=X^3+p.val.1*X+p.val.2 := by simpa [W,shortCurve] using (Affine.equation_iff _ _).mp hXY.1
    have hXne : X ≠ x := by
      intro he
      have hYY : Y^2=y^2 := by rw [hcurve₂,he,← hcurve]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hYY with hh|hh
      · have hh' : Affine.Point.some X Y hXY = P := by change Affine.Point.some X Y hXY = Affine.Point.some x y hxy; rw [Affine.Point.some.injEq]; exact ⟨he,hh⟩
        have hz : P+P=P+0 := by rw [h2P,hh',add_zero]
        exact hP (add_left_cancel hz)
      · have hh' : Affine.Point.some X Y hXY = -P := by
          change _ = -Affine.Point.some x y hxy
          rw [Affine.Point.neg_some,Affine.Point.some.injEq]
          exact ⟨he,by simpa [W,shortCurve,Affine.negY] using hh⟩
        have h3 : 3 • P = 0 := by rw [show (3:ℕ)=2+1 by decide,add_nsmul,two_nsmul,one_nsmul,h2P,hh',neg_add_cancel]
        have h5 : 5 • P = 3 • P+2 • P := by rw [show (5:ℕ)=3+2 by decide,add_nsmul]
        rw [h5,h3,zero_add] at h
        rw [show (3:ℕ)=2+1 by decide,add_nsmul,one_nsmul,h,zero_add] at h3
        exact hP h3
    have h3P : (P+P)+P = -(P+P) := by
      apply eq_neg_of_add_eq_zero_left
      have h5 : 5 • P = (P+P)+P+(P+P) := by
        rw [show (5:ℕ)=2+1+2 by decide,add_nsmul,add_nsmul,one_nsmul,two_nsmul]
      rwa [h5] at h
    rw [h2P,Affine.Point.add_some (fun hh => hXne hh.1),Affine.Point.neg_some,Affine.Point.some.injEq] at h3P
    have hS := h3P.1
    rw [Affine.slope_of_X_ne hXne] at hS
    change ((Y-y)/(X-x))^2+0*_ -0-X-x=X at hS
    simp only [zero_mul,add_zero,sub_zero] at hS
    rw [hY] at hS
    let d := X-x
    have hd : d ≠ 0 := sub_ne_zero.mpr hXne
    have hxd : X=x+d := by dsimp [d]; ring
    rw [hxd] at hX hS
    have hS' : ((-L*d-y-y)/d)^2-(x+d)-x=x+d := by
      convert hS using 1
      ring
    have hLd : (2*y)*L=3*x^2+p.val.1 := by rw [hL]; field_simp
    have he : d^3=2*(3*x^2+p.val.1)*d+4*y^2 := by
      field_simp [hd] at hS'
      linear_combination -hS'-d^2*hX+2*d*hLd
    let F := torsionF2 p.val.1 p.val.2 x
    let G := torsionF3 p.val.1 p.val.2 x
    have hF : F=y^2 := hcurve.symm
    have hG : G= -4*F*d := by
      dsimp [F,G,torsionF2,torsionF3]
      have hh := congrArg (fun z : K => z^2) hLd
      linear_combination hh+4*y^2*hX-4*d*hcurve-12*x*hcurve
    refine ⟨x,?_⟩
    rw [torsionF5_rewrite]
    change 32*F^2*((3*x^2+p.val.1)*G-8*F^2)-G^3=0
    rw [hG,hF]
    linear_combination 64*y^6*he

end SelmerRank
