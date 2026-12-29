import SelmerRank.GeometricTwoTorsionCard

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K} {m : ℕ}

omit [NumberField K] in
/-- A trivial cohomology class has a fixed affine torsion point. -/
theorem cocycleAction_fixed_of_zero (c : TorsionCocycle W m) (hc : cocycleClass c = 0) :
    ∃ P : GeometricTorsion W m, ∀ σ, cocycleAction c σ P = P := by
  obtain ⟨Q,hQ,hc⟩ := (cocycleClass_eq_zero c).mp hc
  refine ⟨⟨-Q,by simp [hQ]⟩,?_⟩
  intro σ
  apply Subtype.ext
  change c.val σ+galoisPointMap W σ (-Q) = -Q
  rw [hc,coboundary,map_neg]
  abel

/-- Translation by a 4-torsion point gives a coset of E[2] in E[4]. -/
def fourTorsionCoset (Q : GeometricTorsion W 4) : Set (GeometricTorsion W 4) :=
  {P | 2 • (P.val+Q.val)=0}

def fourTorsionCosetEquiv (Q : GeometricTorsion W 4) :
    GeometricTorsion W 2 ≃ fourTorsionCoset Q where
  toFun P := ⟨⟨P.val-Q.val,by
    rw [nsmul_sub,Q.property,show (4:ℕ)=2*2 by decide,mul_nsmul,P.property,nsmul_zero,sub_zero]⟩,by
    change 2 • (P.val-Q.val+Q.val)=0
    rw [sub_add_cancel,P.property]⟩
  invFun P := ⟨P.val.val+Q.val,P.property⟩
  left_inv P := Subtype.ext (sub_add_cancel _ _)
  right_inv P := Subtype.ext (Subtype.ext (add_sub_cancel_right _ _))

omit [NumberField K] in
/-- A four-cocycle induced from level two preserves an actual translate
of the two-torsion subgroup in its affine action. -/
theorem fourTorsionCoset_invariant (c : TorsionCocycle W 4) (b : TorsionCocycle W 2)
    (Q : GeometricTorsion W 4)
    (hc : ∀ σ, c.val σ = b.val σ + coboundary W Q.val σ) :
    ∀ σ P, P ∈ fourTorsionCoset Q → cocycleAction c σ P ∈ fourTorsionCoset Q := by
  intro σ P hP
  change 2 • (P.val+Q.val)=0 at hP
  change 2 • (c.val σ+galoisPointMap W σ P.val+Q.val)=0
  rw [hc,coboundary]
  have he : b.val σ + (galoisPointMap W σ Q.val - Q.val) + galoisPointMap W σ P.val + Q.val =
      b.val σ + galoisPointMap W σ (P.val+Q.val) := by rw [map_add]; abel
  rw [he,nsmul_add,b.torsion,← map_nsmul,hP,map_zero,zero_add]

theorem fourTorsion_smallOrder_coset (h : NoRationalTwoTorsion W)
    (hdiv : ∀ Q : GeometricPoints W, ∃ P, 2 • P=Q)
    (c : TorsionCocycle W 4) (hc : 2 • cocycleClass c = 0) :
    ∃ Q : GeometricTorsion W 4,
      ∀ σ P, P ∈ fourTorsionCoset Q → cocycleAction c σ P ∈ fourTorsionCoset Q := by
  obtain ⟨b,hb⟩ := levelRaise_two_four_range h hdiv (cocycleClass c) hc
  induction b using Quotient.inductionOn with
  | _ b =>
    change cocycleClass (cocycleRaise (show 2 ∣ 4 by decide) b) = cocycleClass c at hb
    obtain ⟨Q,hQ,hc⟩ := Quotient.exact hb.symm
    exact ⟨⟨Q,hQ⟩,fourTorsionCoset_invariant c b ⟨Q,hQ⟩ hc⟩

theorem actualFourTorsion_smallOrder_nontransitive (hG : GeometricMultiplicationInput K)
    (E : IsoClass K) (h : NoRationalTwoTorsion (shortCurve E.out))
    (c : TorsionCocycle (shortCurve E.out) 4) (hc : 2 • cocycleClass c=0) :
    ∃ S : Set (GeometricTorsion (shortCurve E.out) 4),
      Nat.card S = 4 ∧ S ≠ Set.univ ∧
        ∀ σ P, P ∈ S → cocycleAction c σ P ∈ S := by
  obtain ⟨Q,hQ⟩ := fourTorsion_smallOrder_coset h (hG E 2 (by decide)).1 c hc
  let S := fourTorsionCoset Q
  have hcard : Nat.card S = 4 :=
    (Nat.card_congr (fourTorsionCosetEquiv Q)).symm.trans (actualGeometricTwoTorsion_card hG E)
  refine ⟨S,hcard,?_,hQ⟩
  intro he
  rw [he,Nat.card_congr (Equiv.Set.univ _),actualGeometricFourTorsion_card hG E] at hcard
  omega

end SelmerRank
