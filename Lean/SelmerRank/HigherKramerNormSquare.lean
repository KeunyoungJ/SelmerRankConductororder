import SelmerRank.HigherKramerSquareTrace

/-! A rational root with square differences on all extension points
has square differences on norm points over the base field. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] [CharZero F] (d : Fˣ) (h : ∀ z : F, z^2 ≠ d.val)
local notation "L" => QuadraticField d h
local notation "i" => algebraMap F L
variable (W : WeierstrassCurve F) [W.IsShortNF]
local instance kramerNormSquareChar : CharZero L := charZero_of_injective_algebraMap (i).injective

theorem kramer_norm_square (r : F) (hr : shortRhs W r = 0)
    (hs : ∀ x y : L, (W⁄L).toAffine.Nonsingular x y → x ≠ i r → ∃ z : L, z^2 = x-i r)
    (a b : F) (hP : W.toAffine.Nonsingular a b) (_ha : a ≠ r)
    (P : (W⁄L).toAffine.Point) (hp : ellipticNorm W P = .some a b hP) :
    ∃ z : F, z^2 = a-r := by
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut d h
  have hN := congrArg (finiteExtensionPointMap («L»:=L) W) hp
  rw [ellipticNorm_map,quadratic_trace_pair W σ hσ (quadraticField_finrank d h)] at hN
  let V := W⁄L
  let : V.IsShortNF := by
    constructor <;> simp [V,WeierstrassCurve.baseChange]
  cases P with
  | zero =>
    change (0 : V.toAffine.Point) + finiteExtensionGaloisMap W σ 0 = _ at hN
    rw [map_zero,zero_add] at hN
    exact False.elim (Affine.Point.some_ne_zero _ hN.symm)
  | some x y hp' =>
    have hxy : V.toAffine.Nonsingular x y := hp'
    have hσxy : V.toAffine.Nonsingular (σ x) (σ y) :=
      (Affine.baseChange_nonsingular W.toAffine σ.toAlgHom.injective x y).mpr hp'
    have hx : y^2 = x^3 + i W.a₄ * x + i W.a₆ := shortPoint_equation V x y hxy
    have hz : (σ y)^2 = (σ x)^3 + i W.a₄ * (σ x) + i W.a₆ := shortPoint_equation V _ _ hσxy
    have hroot : (i r)^3 + i W.a₄ * i r + i W.a₆ = 0 := by
      rw [←map_pow,←map_mul,←map_add,←map_add,show r^3+W.a₄*r+W.a₆=0 from hr,map_zero]
    have hsum : Affine.Point.some x y hxy + Affine.Point.some (σ x) (σ y) hσxy =
        finiteExtensionPointMap W (.some a b hP) := hN
    have hn : x ≠ i r := by
      intro he
      have hy : y = 0 := by rw [he,hroot,sq_eq_zero_iff] at hx; exact hx
      have hh : Affine.Point.some (σ x) (σ y) hσxy = -(Affine.Point.some x y hxy) := by
        rw [Affine.Point.neg_some,Affine.Point.some.injEq,shortPoint_negY,he,hy,σ.commutes,map_zero,neg_zero]
        exact ⟨rfl,rfl⟩
      rw [hh,add_neg_cancel] at hsum
      exact Affine.Point.some_ne_zero _ hsum.symm
    by_cases he : x = σ x
    · have ey : y = σ y := by
        have ht : y^2 = (σ y)^2 := by rw [hx,hz,←he]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with hr'|hr'
        · exact hr'
        have hh : Affine.Point.some (σ x) (σ y) hσxy = -(Affine.Point.some x y hxy) := by
          rw [Affine.Point.neg_some,Affine.Point.some.injEq,shortPoint_negY]
          exact ⟨he.symm,(neg_eq_iff_eq_neg.mpr hr').symm⟩
        rw [hh,add_neg_cancel] at hsum
        exact False.elim (Affine.Point.some_ne_zero _ hsum.symm)
      rw [show Affine.Point.some (σ x) (σ y) hσxy = Affine.Point.some x y hxy from
        (Affine.Point.some.injEq ..).mpr ⟨he.symm,ey.symm⟩,←two_nsmul] at hsum
      have hy : y ≠ 0 := by
        intro e
        rw [two_nsmul,Affine.Point.add_self_of_Y_eq (by rw [shortPoint_negY,e,neg_zero])] at hsum
        exact Affine.Point.some_ne_zero _ hsum.symm
      obtain ⟨_,hd⟩ := shortPoint_double_formula V x y hxy hy
      rw [hd] at hsum
      let m := (3*x^2+i W.a₄)/(2*y)
      have h₁ : m^2-2*x = i a := (Affine.Point.some.inj hsum).1
      have h₂ : σ m = m := by
        unfold m
        rw [map_div₀,map_add,map_mul,map_mul,map_pow,map_ofNat,map_ofNat,σ.commutes,←he,←ey]
      apply kramer_square_trace d h σ hσ x (i r) (y+m*(i r-x)) _ hn (σ.commutes _) _ _ (hs x y hxy hn)
      · rw [map_add,map_mul,map_sub,h₂,←he,←ey,σ.commutes]
      rw [map_sub,←h₁,←he,←pow_two]
      exact kramer_line_tangent _ _ _ _ _ hroot hx (mul_ne_zero (by norm_num) hy)
    · obtain ⟨_,hd⟩ := shortPoint_add_formula V x y _ _ hxy hσxy he
      rw [hd] at hsum
      let m := (y-σ y)/(x-σ x)
      have h₁ : m^2-x-σ x = i a := (Affine.Point.some.inj hsum).1
      have h₂ : σ m = m := by
        unfold m
        rw [map_div₀,map_sub,map_sub,hilbert_involutive d h σ hσ,hilbert_involutive d h σ hσ,
          ←neg_sub y (σ y),←neg_sub x (σ x),neg_div_neg_eq]
      apply kramer_square_trace d h σ hσ x (i r) (y+m*(i r-x)) _ hn (σ.commutes _) _ _ (hs x y hxy hn)
      · rw [map_add,map_mul,map_sub,h₂,σ.commutes]
        have hm : m * (x-σ x) = y-σ y := div_mul_cancel₀ _ (sub_ne_zero.mpr he)
        linear_combination hm
      rw [map_sub,←h₁]
      exact kramer_line_secant _ _ _ _ _ _ _ hroot hx hz he

end SelmerRank.HigherRecord


