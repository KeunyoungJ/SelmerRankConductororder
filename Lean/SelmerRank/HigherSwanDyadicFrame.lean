import SelmerRank.HigherSwanSeparated

/-! Four distinct flex abscissae on an integral model of the original
curve, with the division field and its inertia action kept fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve Polynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
local notation "F" => LocalField v
local notation "L" => localDivisionField v W
local notation "I" => lowerSubgroup v L 0
local notation "U" => nonzeroLocalTorsion v W
local notation "B" => localExtensionIntegers v L
local notation "M" => Ideal.jacobson (⊥ : Ideal (localExtensionIntegers v L))
local notation "τ" => localIntegralMap v L

theorem swan_flex_pair (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0) :
    ∃ (P Q : U), P.val ≠ Q.val ∧ P.val ≠ -Q.val := by
  have hc := local_nonzero_torsion_card v W hW
  rw [auxiliaryPrime,ite_eq_left hv] at hc
  let : Finite U := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  have hpos : 0 < Nat.card U := by rw [hc]; decide
  obtain ⟨P⟩ := Finite.card_pos_iff.mp hpos
  by_contra h
  push Not at h
  let f : U → Bool := fun x => decide (P.val = x.val)
  have hi : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    by_cases hx : P.val = x.val
    · have hy : P.val = y.val := by simpa [f,hx] using e
      exact hx.symm.trans hy
    · have hy : P.val ≠ y.val := by simpa [f,hx] using e
      exact neg_injective ((h P x hx).symm.trans (h P y hy))
  have he := Nat.card_le_card_of_injective f hi
  rw [hc,Nat.card_eq_fintype_card,Fintype.card_bool] at he
  omega


attribute [local instance] swanDecidable

theorem swan_flex_frame (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (C : VariableChange F) :
    ∃ p : Fin 4 → ((C • W)⁄L).toAffine.Point,
      (∀ i, p i ≠ 0 ∧ 3 • p i = 0) ∧ ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ -p j := by
  let : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hW⟩
  obtain ⟨P,Q,hp,hq⟩ := swan_flex_pair v W hv hW
  have hs : auxiliaryPrime v = 3 := ite_eq_left hv
  have hp₁ : 3 • (P.val : (W⁄L).toAffine.Point) = 0 := by
    have h : auxiliaryPrime v • (P.val : (W⁄L).toAffine.Point) = 0 := by
      convert P.property.1 using 1
      congr 9
      all_goals exact Subsingleton.elim _ _
    exact (congrArg (fun n : ℕ => n • P.val) hs).symm.trans h
  have hq₁ : 3 • (Q.val : (W⁄L).toAffine.Point) = 0 := by
    have h : auxiliaryPrime v • (Q.val : (W⁄L).toAffine.Point) = 0 := by
      convert Q.property.1 using 1
      congr 9
      all_goals exact Subsingleton.elim _ _
    exact (congrArg (fun n : ℕ => n • Q.val) hs).symm.trans h
  obtain ⟨e,_⟩ := swan_change_points v L W C
  have ha : e.symm P.val ≠ 0 := fun h => P.property.2 (e.symm.injective (h.trans (map_zero _).symm))
  have hb : e.symm Q.val ≠ 0 := fun h => Q.property.2 (e.symm.injective (h.trans (map_zero _).symm))
  have hc : e.symm P.val ≠ -e.symm Q.val := by
    intro h
    rw [←map_neg] at h
    apply hq
    exact e.symm.injective h
  exact ⟨_,swan_flex_axes ((C • W)⁄L) (e.symm P.val) (e.symm Q.val)
    (by rw [←map_nsmul,hp₁,map_zero]) (by rw [←map_nsmul,hq₁,map_zero])
    ha hb (e.symm.injective.ne hp) hc⟩


theorem swan_flex_negated (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (C : VariableChange F) (z : I) (hz : z^2 = 1) (hz' : z ≠ 1)
    (P : ((C • W)⁄L).toAffine.Point) (hp : 3 • P = 0) :
    Affine.Point.map (W':=(C • W).toAffine) z.val.toAlgHom P = -P := by
  let : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hW⟩
  obtain ⟨e,he⟩ := swan_change_points v L W C
  apply e.injective
  rw [←he,map_neg]
  exact swan_involution_action v W hv hW z hz hz' (e P) (by rw [←map_nsmul,hp,map_zero])

theorem swan_flex_coordinates (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (C : VariableChange F) (ha : (C • W).IsIntegral (LocalIntegers v))
    (z : I) (hz : z^2 = 1) (hz' : z ≠ 1) :
    ∃ (x y : Fin 4 → B), Function.Injective (fun i => (x i).val) ∧
      (∀ i, ((C • W)⁄L).Ψ₃.eval (x i).val = 0 ∧
        ((C • W)⁄L).toAffine.Equation (x i).val (y i).val ∧
        z.val (x i).val = (x i).val ∧
        z.val (y i).val = ((C • W)⁄L).toAffine.negY (x i).val (y i).val) := by
  obtain ⟨p,hp,he⟩ := swan_flex_frame v W hv hW C
  obtain ⟨x,y,h,hh,hi,hr⟩ := swan_torsion_frame v L (C • W) hv ha p hp he
  have hy (i : Fin 4) : y i ∈ B := by
    have ht := (hp i).2
    rw [hh] at ht
    exact (swan_torsion_coordinates v L hv (C • W) ha _ _ _ ht).2
  refine ⟨x,fun i => ⟨y i,hy i⟩,hi,fun i => ⟨hr i,(h i).1,?_⟩⟩
  have hf := swan_flex_negated v W hv hW C z hz hz' (p i) (hp i).2
  rw [hh,Affine.Point.map_some,Affine.Point.neg_some,Affine.Point.some.injEq] at hf
  exact hf

end SelmerRank.HigherRecord
