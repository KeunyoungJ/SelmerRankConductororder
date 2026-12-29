import SelmerRank.ShortTriplingSurjective

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open WeierstrassCurve Polynomial
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

/-- An actual odd-order division polynomial whose roots all have
nonzero y-coordinate gives two distinct points per root and the identity. -/
theorem shortOddTorsionCard (m : ℕ) (P : F[X]) (hP : P≠0)
    (hroot : ∀ (x y : F) (hxy : W.toAffine.Nonsingular x y),
      m • Affine.Point.some x y hxy=0 ↔ P.eval x=0)
    (hY : ∀ x, P.eval x=0 → shortRhs W x≠0) :
    Nat.card {Q : W.toAffine.Point // m • Q=0}=1+2*P.roots.toFinset.card := by
  let R := {x : F // x∈P.roots.toFinset}
  have hR (x : R) : P.eval x.val=0 :=
    (Polynomial.mem_roots hP).mp (Multiset.mem_toFinset.mp x.property)
  let y := fun x : R=>(point_over_x W x.val).choose
  have hy (x : R) : W.toAffine.Nonsingular x.val (y x) := (point_over_x W x.val).choose_spec
  let Q (x : R) : W.toAffine.Point := Affine.Point.some x.val (y x) (hy x)
  have hQ (x : R) : m • Q x=0 := (hroot _ _ _).mpr (hR x)
  have hQx (x : R) : (Q x).xRep=![x.val,1] := rfl
  have hQne (x : R) : Q x≠ -(Q x) := by
    have hyn : y x≠0 := by
      intro h
      have he := shortPoint_equation W x.val (y x) (hy x)
      rw [h,zero_pow (by decide : (2:ℕ)≠0)] at he
      exact hY x.val (hR x) he.symm
    obtain ⟨h2,hq⟩ := shortPoint_double_formula W x.val (y x) (hy x) hyn
    intro he
    have hz : 2•Q x=0 := by rw [two_nsmul]; exact (congrArg (Q x+·) he).trans (add_neg_cancel _)
    change 2 • Affine.Point.some x.val (y x) (hy x)=0 at hz
    rw [hq] at hz
    exact Affine.Point.some_ne_zero h2 hz
  let f : Option (R×Bool) → {Q : W.toAffine.Point // m • Q=0}
    | none => ⟨0,by simp⟩
    | some (x,false) => ⟨Q x,hQ x⟩
    | some (x,true) => ⟨-Q x,by rw [smul_neg,hQ,neg_zero]⟩
  have hfx (x : R) (b : Bool) : (f (some (x,b))).val.xRep=![x.val,1] := by
    cases b
    · exact hQx x
    · change (-Q x).xRep=_
      rw [Affine.Point.xRep_neg,hQx]
  have hfi : Function.Injective f := by
    intro a b he
    have hx := congrArg (fun q : {Q : W.toAffine.Point // m • Q=0}=>q.val.xRep) he
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        obtain ⟨x,c⟩ := b
        change (0:W.toAffine.Point).xRep=(f (some (x,c))).val.xRep at hx
        rw [Affine.Point.xRep_zero,hfx] at hx
        exact (zero_ne_one (congrFun hx 1)).elim
    | some a =>
      obtain ⟨x,c⟩ := a
      cases b with
      | none =>
        change (f (some (x,c))).val.xRep=(0:W.toAffine.Point).xRep at hx
        rw [Affine.Point.xRep_zero,hfx] at hx
        exact (one_ne_zero (congrFun hx 1)).elim
      | some b =>
        obtain ⟨z,d⟩ := b
        change (f (some (x,c))).val.xRep=(f (some (z,d))).val.xRep at hx
        rw [hfx,hfx] at hx
        have hxz : x=z := Subtype.ext (congrFun hx 0)
        subst z
        have he' := congrArg Subtype.val he
        cases c <;> cases d
        · rfl
        · exact (hQne x he').elim
        · exact (hQne x he'.symm).elim
        · rfl
  have hfs : Function.Surjective f := by
    intro q
    rcases q with ⟨q,hq⟩
    cases q with
    | zero => exact ⟨none,rfl⟩
    | some x z h' =>
      let r : R := ⟨x,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr ((hroot _ _ _).mp hq))⟩
      have hX : (Affine.Point.some x z h').xRep=(Q r).xRep := by rw [hQx,Affine.Point.xRep_some]
      rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hX with he|he
      · exact ⟨some (r,false),Subtype.ext he.symm⟩
      · exact ⟨some (r,true),Subtype.ext he.symm⟩
  let e := Equiv.ofBijective f ⟨hfi,hfs⟩
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
  omega

theorem shortThreeTorsion_card : Nat.card {Q : W.toAffine.Point // 3 • Q=0}=9 := by
  have hP : shortPsi3Poly W≠0 := ne_zero_of_natDegree_gt (n:=0) (by rw [shortPsi3Poly_degree]; decide)
  rw [shortOddTorsionCard W 3 (shortPsi3Poly W) hP,shortPsi3Poly_roots_card W]
  · intro x y hxy
    rw [shortPsi3Poly_eval]
    exact shortPoint_triple_zero_iff W x y hxy
  · intro x hx
    rw [shortPsi3Poly_eval] at hx
    exact shortPsi3_zero_rhs_ne_zero W x hx

end SelmerRank
