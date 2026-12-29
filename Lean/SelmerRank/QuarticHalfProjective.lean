import SelmerRank.QuarticHalfTransport
import SelmerRank.QuarticPointStabilizer

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup WeierstrassCurve MulOpposite
open scoped Classical MatrixGroups

namespace SelmerRank.QuarticPoint
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

def pointModel : W.toAffine.Point → BinaryQuartic F
  | .zero => canonical W
  | .some x y _ => pointQuartic W.a₄ x y

omit [CharZero F] [W.IsElliptic] in
theorem two_smul_zero_of_y_zero (x : F) (h : W.toAffine.Nonsingular x 0) :
    2 • (Affine.Point.some x 0 h)=0 := by
  rw [two_nsmul,←neg_eq_iff_add_eq_zero,Affine.Point.neg_some,Affine.Point.some.injEq]
  simp [Affine.negY]

omit [CharZero F] [W.IsElliptic] in
theorem some_y_ne_zero_of_double_ne_zero {x y : F} (h : W.toAffine.Nonsingular x y)
    (hd : 2 • (Affine.Point.some x y h) ≠ 0) : y ≠ 0 := by
  intro he
  subst y
  exact hd (two_smul_zero_of_y_zero W x h)

def halfGL : W.toAffine.Point → GL (Fin 2) F
  | .zero => 1
  | .some x y h =>
    if hy : y=0 then rootGL W x (by
      have he := shortPoint_equation W x y h
      rw [hy,zero_pow (by decide : 2≠0),shortRhs] at he
      exact he.symm)
    else GeneralLinearGroup.mkOfDetNeZero (QuarticHalf.pointMatrix W x y) (by
      rw [QuarticHalf.pointMatrix,QuarticHalf.det]
      exact mul_ne_zero (by norm_num) hy)

def halfPGL (Q : W.toAffine.Point) : PGL(Fin 2,F) := ProjGenLinGroup.mk (halfGL W Q)

theorem halfPGL_torsion (Q : Torsion W) : halfPGL W Q.val = rho W Q := by
  rcases Q with ⟨Q,hQ⟩
  cases Q with
  | zero =>
    rw [halfPGL,halfGL,map_one]
    exact (rho_zero W).symm
  | some x y h =>
    have hy : y=0 := by
      rw [twoTorsion_y_eq W h hQ,W.a₁_of_isShortNF,W.a₃_of_isShortNF]
      ring
    subst y
    rw [rho_some]
    simp [halfPGL,halfGL]

theorem halfPGL_spec (Q : W.toAffine.Point) :
    op (halfPGL W Q) • pointModel W (2 • Q) = canonical W := by
  by_cases ht : 2 • Q = 0
  · rw [ht,show halfPGL W Q=rho W ⟨Q,ht⟩ from halfPGL_torsion W ⟨Q,ht⟩]
    exact rho_fixes W _
  cases Q with
  | zero => exact (ht (nsmul_zero 2)).elim
  | some x y h =>
    have hy := some_y_ne_zero_of_double_ne_zero W h ht
    obtain ⟨h',hh⟩ := shortPoint_double_formula W x y h hy
    rw [hh,pointModel,halfPGL,quarticProjective_smul_mk]
    simp only [halfGL,dite_eq_right hy,GeneralLinearGroup.val_mkOfDetNeZero]
    exact QuarticHalf.double_transport W h h' hy hh

omit [CharZero F] in
theorem projective_mk_eq_of_smul {g h : GL (Fin 2) F} {c : F} (hc : c ≠ 0)
    (he : g.val = c • h.val) : ProjGenLinGroup.mk g=ProjGenLinGroup.mk h := by
  symm
  apply ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨Units.mk0 c hc,?_⟩
  apply Units.ext
  ext i j
  rw [generalLinear_right_scalar_entry]
  exact (congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M i j) he).symm

/-- Translation of a half-point by two-torsion, with the zero double
included. The equality is in the actual projective linear group. -/
theorem halfMatrix_diff [IsAlgClosed F] (Q Q' : W.toAffine.Point)
    (hd : 2 • Q' = 2 • Q) :
    halfPGL W Q' = halfPGL W Q * rho W ⟨Q'-Q,by rw [nsmul_sub,hd,sub_self]⟩ := by
  let R : Torsion W := ⟨Q'-Q,by rw [nsmul_sub,hd,sub_self]⟩
  change halfPGL W Q' = halfPGL W Q * rho W R
  by_cases ht : 2 • Q=0
  · have ht' := hd.trans ht
    rw [show halfPGL W Q' = rho W ⟨Q',ht'⟩ from halfPGL_torsion W ⟨Q',ht'⟩,
      show halfPGL W Q = rho W ⟨Q,ht⟩ from halfPGL_torsion W ⟨Q,ht⟩,←rho_add]
    congr 1
    apply Subtype.ext
    change Q'=Q+(Q'-Q)
    abel
  by_cases hR : R.val=0
  · have hq : Q'=Q := sub_eq_zero.mp hR
    have hr : R=(⟨0,by simp⟩ : Torsion W) := Subtype.ext hR
    rw [hr,rho_zero,mul_one,hq]
  have ht' : 2 • Q' ≠ 0 := hd.trans_ne ht
  cases Q with
  | zero => exact (ht (nsmul_zero 2)).elim
  | some u v hq =>
    cases Q' with
    | zero => exact (ht' (nsmul_zero 2)).elim
    | some u' v' hq' =>
      have hv := some_y_ne_zero_of_double_ne_zero W hq ht
      have hv' := some_y_ne_zero_of_double_ne_zero W hq' ht'
      have hRval : R.val = Affine.Point.some u' v' hq' - Affine.Point.some u v hq := rfl
      rcases R with ⟨R,hRt⟩
      cases R with
      | zero => exact (hR rfl).elim
      | some r y hr =>
        have hy : y=0 := by
          rw [twoTorsion_y_eq W hr hRt,W.a₁_of_isShortNF,W.a₃_of_isShortNF]
          ring
        subst y
        have hsub : Affine.Point.some u' v' hq' - Affine.Point.some u v hq =
            Affine.Point.some r 0 hr := hRval.symm
        obtain ⟨hn,he⟩ := QuarticHalf.pointMatrix_add_torsion W hq hq' hr hv hv' hsub
        rw [rho_some,halfPGL,halfPGL,←map_mul]
        symm
        apply projective_mk_eq_of_smul hn
        simpa [halfGL,dite_eq_right hv,dite_eq_right hv',rootGL] using he

end SelmerRank.QuarticPoint
