import SelmerRank.HigherKramerNormPoint
import SelmerRank.HigherKramerRootHalf

/-! A norm equal to a rational two-torsion point forces
the derivative of the cubic at its root to be a field norm. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] [CharZero F] (d : Fˣ) (h : ∀ z : F, z^2 ≠ d.val)
local notation "L" => QuadraticField d h
local notation "i" => algebraMap F L
variable (W : WeierstrassCurve F) [W.IsShortNF]
local instance kramerDerivativeChar : CharZero L := charZero_of_injective_algebraMap (i).injective

omit [CharZero F] in
theorem kramer_derivative_product (x y r z a b m : F)
    (hr : r^3+a*r+b = 0) (hx : y^2 = x^3+a*x+b)
    (hm : m^2-x-z = r) (hy : m*(x-r) = y) (hn : x ≠ r) :
    (x-r)*(z-r) = 3*r^2+a := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  rw [←hy] at hx
  linear_combination hx + hr - (x-r)^2*hm

theorem kramer_derivative_norm (r : F) (hr : shortRhs W r = 0)
    (hr' : W.toAffine.Nonsingular r 0) (hn : 3*r^2+W.a₄ ≠ 0)
    (P : (W⁄L).toAffine.Point) (hp : ellipticNorm W P = .some r 0 hr') :
    Units.mk0 (3*r^2+W.a₄) hn ∈ quadraticNorms d := by
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut d h
  have hN := congrArg (finiteExtensionPointMap («L»:=L) W) hp
  rw [ellipticNorm_map,quadratic_trace_pair W σ hσ (quadraticField_finrank d h)] at hN
  let V := W⁄L
  let : V.IsShortNF := by constructor <;> simp [V,WeierstrassCurve.baseChange]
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
        finiteExtensionPointMap W (.some r 0 hr') := hN
    have hne : x ≠ i r := by
      intro he
      have hy : y = 0 := by rw [he,hroot,sq_eq_zero_iff] at hx; exact hx
      have hh : Affine.Point.some (σ x) (σ y) hσxy = -(Affine.Point.some x y hxy) := by
        rw [Affine.Point.neg_some,Affine.Point.some.injEq,shortPoint_negY,he,hy,σ.commutes,map_zero,neg_zero]
        exact ⟨rfl,rfl⟩
      rw [hh,add_neg_cancel] at hsum
      exact Affine.Point.some_ne_zero _ hsum.symm
    have hprod : (x-i r)*(σ x-i r) = 3*(i r)^2+i W.a₄ := by
      by_cases he : x = σ x
      · have ey : y = σ y := by
          have ht : y^2 = (σ y)^2 := by rw [hx,hz,←he]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with hr''|hr''
          · exact hr''
          have hh : Affine.Point.some (σ x) (σ y) hσxy = -(Affine.Point.some x y hxy) := by
            rw [Affine.Point.neg_some,Affine.Point.some.injEq,shortPoint_negY]
            exact ⟨he.symm,(neg_eq_iff_eq_neg.mpr hr'').symm⟩
          rw [hh,add_neg_cancel] at hsum
          exact False.elim (Affine.Point.some_ne_zero _ hsum.symm)
        rw [show Affine.Point.some (σ x) (σ y) hσxy = Affine.Point.some x y hxy from
          (Affine.Point.some.injEq ..).mpr ⟨he.symm,ey.symm⟩,←two_nsmul] at hsum
        have hP : V.toAffine.Nonsingular (i r) 0 := by
          have hh := (Affine.baseChange_nonsingular W.toAffine (Algebra.ofId F L).injective r 0).mpr hr'
          rw [map_zero] at hh
          exact hh
        rw [show finiteExtensionPointMap W (.some r 0 hr') = Affine.Point.some (i r) 0 hP from
          (Affine.Point.some.injEq ..).mpr ⟨rfl,map_zero _⟩] at hsum
        obtain ⟨m,hm⟩ := shortPoint_double_formula V x y hxy (by
          intro e
          rw [two_nsmul,Affine.Point.add_self_of_Y_eq (by rw [shortPoint_negY,e,neg_zero])] at hsum
          exact Affine.Point.some_ne_zero _ hsum.symm)
        rw [hm] at hsum
        let l := shortTangentNumerator V x/(2*y)
        have h₁ : l^2-2*x = i r := (Affine.Point.some.inj hsum).1
        have h₂ : l*(x-(l^2-2*x))-y = 0 := (Affine.Point.some.inj hsum).2
        rw [h₁] at h₂
        exact kramer_derivative_product x y _ _ _ _ l hroot hx
          (by rw [←he]; linear_combination h₁) (sub_eq_zero.mp h₂) hne
      · obtain ⟨_,hd⟩ := shortPoint_add_formula V x y _ _ hxy hσxy he
        rw [hd] at hsum
        let m := (y-σ y)/(x-σ x)
        have h₁ : m^2-x-σ x = i r := (Affine.Point.some.inj hsum).1
        have h₂ : m*(x-(m^2-x-σ x))-y = i 0 := (Affine.Point.some.inj hsum).2
        rw [h₁,map_zero] at h₂
        exact kramer_derivative_product x y _ _ _ _ m hroot hx h₁ (sub_eq_zero.mp h₂) hne
    obtain ⟨a,b,he₁,he₂⟩ := hilbert_coordinates d h σ hσ (x-i r)
    refine ⟨a,b,(i).injective ?_⟩
    rw [Units.val_mk0,map_sub,map_pow,map_mul,map_pow,←quadraticRoot_sq,map_add,map_mul,map_ofNat,map_pow,
      ←hprod,show σ x-i r = σ (x-i r) by rw [map_sub,σ.commutes],he₂,he₁]
    ring

end SelmerRank.HigherRecord

