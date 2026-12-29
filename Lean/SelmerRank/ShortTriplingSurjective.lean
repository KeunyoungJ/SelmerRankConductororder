import SelmerRank.ShortTripling

set_option autoImplicit false
noncomputable section
open WeierstrassCurve Polynomial
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

/-- Multiplication by three on the actual geometric short Weierstrass
point group is surjective. -/
theorem shortTripling_surjective : Function.Surjective (nsmulAddMonoidHom (α:=W.toAffine.Point) 3) := by
  intro P
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some x y hxy =>
    let E := shortTripleEquation W x
    have hd : E.natDegree=9 := shortTripleEquation_degree W x
    have hE : E≠0 := ne_zero_of_natDegree_gt (n:=0) (by rw [hd]; decide)
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_root E (by rw [degree_eq_natDegree hE,hd]; decide)
    have he := sub_eq_zero.mp (by
      have h : E.eval u=0 := hu
      rw [shortTripleEquation_eval] at h
      exact h)
    have hψ : shortPsi3 W u≠0 := by
      intro hz
      apply shortPhi3_ne_zero_of_psi_zero W u hz
      rw [he,hz,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
    have hx : shortPhi3 W u/(shortPsi3 W u)^2=x := (div_eq_iff (pow_ne_zero _ hψ)).mpr he
    obtain ⟨v,hv⟩ := point_over_x W u
    let Q : W.toAffine.Point := Affine.Point.some u v hv
    obtain ⟨z,hz,hQ⟩ := shortPoint_triple_formula W u v hv hψ
    have hX : (3•Q).xRep=(Affine.Point.some x y hxy).xRep := by
      change (3 • Affine.Point.some u v hv).xRep=_
      rw [hQ,Affine.Point.xRep_some,Affine.Point.xRep_some,hx]
    rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hX with h|h
    · exact ⟨Q,h⟩
    · refine ⟨-Q,?_⟩
      change 3 • (-Q)=_
      rw [smul_neg,h,neg_neg]

end SelmerRank
