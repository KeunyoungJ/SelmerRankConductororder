import SelmerRank.HigherQuadricTranslatePoint
import SelmerRank.HigherPencilAction

/-! The projectivity of the pencil measures the double of the translating point. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix WeierstrassCurve MulOpposite
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup
attribute [local instance] QuadricAdelicAction.action
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

abbrev QuadricStab := MulAction.stabilizer (GroupFour F) (SectionKernel.quadricSection W.a₄ W.a₆)

def pencilStab (g : QuadricStab W) : QuarticPoint.Stabilizer W :=
  ⟨op (pencilMap g.val),pencil_fixes ![W.a₄,W.a₆] _ g.property⟩

def pencilTorsion (g : QuadricStab W) : W.toAffine.Point :=
  (QuarticPoint.equiv W (pencilStab W g)).val

theorem pencil_torsion_zero (g : QuadricStab W) :
    pencilTorsion W g = 0 ↔ pencilMap g.val = 1 := by
  have he : pencilTorsion W g = 0 ↔ pencilStab W g = 1 := by
    rw [←QuarticPoint.equiv_one W]
    exact ⟨fun h => (QuarticPoint.equiv W).injective (Subtype.ext h),fun h => by rw [pencilTorsion,h]⟩
  rw [he]
  exact ⟨fun h => congrArg (fun s => s.val.unop) h,fun h => Subtype.ext (congrArg op h)⟩

theorem pencil_torsion_add [IsAlgClosed F] (g h : QuadricStab W) :
    pencilTorsion W (g*h) = pencilTorsion W g + pencilTorsion W h := by
  have he : pencilStab W (g*h) = pencilStab W h * pencilStab W g := Subtype.ext (congrArg op (map_mul _ _ _))
  rw [pencilTorsion,he,QuarticPoint.equiv_mul,add_comm]
  rfl

theorem pencil_lift_four (g : QuadricStab W) (u : F) (h : W.toAffine.Nonsingular u 0)
    (ht : 2 • (Affine.Point.some u 0 h : W.toAffine.Point) = 0)
    (a : Kernel F) (ha : project a = g.val) (c : F) (hc : c ≠ 0)
    (he : a.val.1.val = c • quarticRootTranslation W.a₄ u) :
    pencilTorsion W g = .some u 0 h := by
  let t : QuarticPoint.Torsion W := ⟨_,ht⟩
  have e : QuarticPoint.rho W t = pencilMap g.val := by
    rw [QuarticPoint.rho_some,←ha,pencil_project]
    apply ProjGenLinGroup.mk_eq_mk_iff.mpr
    refine ⟨Units.mk0 c hc,Units.ext ?_⟩
    rw [Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,he]
    ext i j
    rw [Matrix.mul_diagonal]
    exact mul_comm _ _
  have hs : (QuarticPoint.equiv W).symm t = pencilStab W g := Subtype.ext (unop_injective e)
  rw [pencilTorsion,←hs,Equiv.apply_symm_apply]

theorem quadric_translation_exists (P : W.toAffine.Point) (hP : 4 • P = 0) :
    ∃ g : QuadricStab W, pencilTorsion W g = 2 • P ∧
      ∀ Q, MovesFour g.val (quadricPoint W Q) (quadricPoint W (P+Q)) := by
  cases P with
  | zero =>
    refine ⟨1,?_,fun Q => ?_⟩
    · rw [show (Affine.Point.zero : W.toAffine.Point) = 0 from rfl,nsmul_zero,pencil_torsion_zero]
      exact map_one _
    · rw [show (Affine.Point.zero : W.toAffine.Point) = 0 from rfl,zero_add]
      exact ⟨1,map_one _,1,one_ne_zero,by change (1 : Matrix (Fin 4) (Fin 4) F) *ᵥ _ = _; rw [one_mulVec,one_smul]⟩
  | some p q h =>
    have hp := shortPoint_equation W p q h
    by_cases hq : q = 0
    · subst q
      have hu : p^3+W.a₄*p+W.a₆=0 := by simpa [shortRhs] using hp.symm
      have hd := cubicRoot_derivative_ne_zero _ _ _ (QuarticPoint.canonical_nonsingular W) hu
      obtain ⟨a,ha,h₁,h₂⟩ := two_stabilizer _ _ _ hu hd
      have ht : 2 • (Affine.Point.some p 0 h : W.toAffine.Point) = 0 := by
        rw [two_nsmul,←neg_eq_iff_add_eq_zero,Affine.Point.neg_some,Affine.Point.some.injEq]
        simp [Affine.negY]
      refine ⟨⟨project a,ha⟩,?_,shifted_two_motion W p h a h₂⟩
      rw [ht,pencil_torsion_zero,pencil_project]
      have he : a.val.1 = GeneralLinearGroup.scalar (Fin 2) (Units.mk0 _ (pow_ne_zero 2 (inv_ne_zero hd))) :=
        Units.ext (by
          rw [h₁,two_pencil_scalar,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply]
          ext i j
          simp [diagonal_apply,one_apply])
      rw [he,ProjGenLinGroup.mk_scalar]
    · let m := shortTangentNumerator W p/(2*q)
      let u := m^2-2*p
      let v := m*(p-u)-q
      obtain ⟨h',e⟩ := shortPoint_double_formula W p q h hq
      change W.toAffine.Nonsingular u v at h'
      change 2 • (Affine.Point.some p q h : W.toAffine.Point) = .some u v h' at e
      have ht : 2 • (Affine.Point.some u v h' : W.toAffine.Point) = 0 := by
        rw [←e,←mul_nsmul]
        exact hP
      have hv : v = 0 := by
        rw [twoTorsion_y_eq W h' ht,W.a₁_of_isShortNF,W.a₃_of_isShortNF]
        ring
      have h₀ : W.toAffine.Nonsingular u 0 := hv ▸ h'
      have e' : 2 • (Affine.Point.some p q h : W.toAffine.Point) = .some u 0 h₀ :=
        e.trans (Affine.Point.some.injEq .. |>.mpr ⟨rfl,hv⟩)
      have hu : u^3+W.a₄*u+W.a₆=0 := by simpa [shortRhs] using (shortPoint_equation W u 0 h₀).symm
      have hm : m*(p-u)=q := sub_eq_zero.mp hv
      obtain ⟨hr,hm',hd,he⟩ := shifted_four_data W.a₄ W.a₆ p q m u hp hu hq
        (by dsimp only [u]; ring) hm
      obtain ⟨a,ha,h₁,h₂⟩ := four_stabilizer _ _ _ _ _ hu hr hm' hd he
      refine ⟨⟨project a,ha⟩,?_,shifted_four_motion W p q h u m hu hd he hm h₀ e' a h₂⟩
      rw [e']
      refine pencil_lift_four W _ u h₀ (by rw [←e',←mul_nsmul]; exact hP) a rfl ((-4*m^2*(p-u)^4)⁻¹)
        (inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hm')) (pow_ne_zero _ hr))) ?_
      exact h₁.trans (four_pencil_scalar _ _ _ _ hr hm' hd)

end SelmerRank.HigherSiegel
