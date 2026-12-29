import SelmerRank.ShortFiveMultiplication
import SelmerRank.ShortFiveDivisionRoots
import SelmerRank.ShortOddTorsionCard

set_option autoImplicit false
noncomputable section
open WeierstrassCurve Polynomial
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

theorem shortFiveMultiplication_surjective : Function.Surjective (nsmulAddMonoidHom (α:=W.toAffine.Point) 5) := by
  intro P
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some x y hxy =>
    let E := shortFiveEquation W x
    have hd : E.natDegree=25 := shortFiveEquation_degree W x
    have hE : E≠0 := ne_zero_of_natDegree_gt (n:=0) (by rw [hd]; decide)
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_root E (by rw [degree_eq_natDegree hE,hd]; decide)
    have he := sub_eq_zero.mp (by
      have h : E.eval u=0 := hu
      rw [shortFiveEquation_eval] at h
      exact h)
    have hψ : shortPsi5 W u≠0 := by
      intro hz
      apply shortPhi5_ne_zero_of_psi_zero W u hz
      rw [he,hz,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
    have hx : shortPhi5 W u/(shortPsi5 W u)^2=x := (div_eq_iff (pow_ne_zero _ hψ)).mpr he
    obtain ⟨v,hv⟩ := point_over_x W u
    let Q : W.toAffine.Point := Affine.Point.some u v hv
    have hX := shortPoint_five_xRep_formula W u v hv hψ
    rw [hx] at hX
    change (5•Q).xRep=(Affine.Point.some x y hxy).xRep at hX
    rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hX with h|h
    · exact ⟨Q,h⟩
    · refine ⟨-Q,?_⟩
      change 5 • (-Q)=_
      rw [smul_neg,h,neg_neg]

theorem shortFiveTorsion_card : Nat.card {Q : W.toAffine.Point // 5 • Q=0}=25 := by
  have hP : shortPsi5Poly W≠0 := ne_zero_of_natDegree_gt (n:=0) (by rw [shortPsi5Poly_degree]; decide)
  rw [shortOddTorsionCard W 5 (shortPsi5Poly W) hP,shortPsi5Poly_roots_card W]
  · intro x y hxy
    rw [shortPsi5Poly_eval]
    exact shortPoint_five_zero_iff W x y hxy
  · intro x hx
    rw [shortPsi5Poly_eval] at hx
    exact (shortPsi5_root_factors_nonzero W x hx).1

end SelmerRank
