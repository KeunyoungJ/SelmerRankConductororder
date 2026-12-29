import SelmerRank.HigherKramerResidue
import SelmerRank.EllipticNorm

/-! Trace surjectivity over a quadratic extension of a finite field. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open WeierstrassCurve Polynomial
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k l : Type} [Field k] [Fintype k] [Field l] [Fintype l] [Algebra k l]
local notation "M" => AlgebraicClosure k
local notation "σ" => FiniteField.frobeniusAlgHom k M
variable (e : l →ₐ[k] AlgebraicClosure k)

theorem residue_trace_fixed (h : Module.finrank k l = 2) (x : M) (hx : σ (σ x) = x) :
    ∃ y : l, e y = x := by
  by_contra hn
  let p : M[X] := Polynomial.X^(Fintype.card l) - Polynomial.X
  let S := Finset.univ.image e
  have hp : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero M Fintype.one_lt_card
  have hc : (insert x S).val ⊆ p.roots := by
    intro z hz
    rw [Polynomial.mem_roots hp,Polynomial.IsRoot,show p = Polynomial.X^(Fintype.card l) - Polynomial.X from rfl,
      Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,sub_eq_zero]
    rcases Finset.mem_insert.mp (show z ∈ insert x S from hz) with h'|h'
    · subst z
      rw [Module.card_eq_pow_finrank (K:=k) (V:=l),h,pow_two,pow_mul]
      exact hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h'
    rw [←map_pow,FiniteField.pow_card]
  have h' := Polynomial.card_le_degree_of_subset_roots hc
  rw [Finset.card_insert_of_notMem (fun a => hn (by
      obtain ⟨y,_,he⟩ := Finset.mem_image.mp a
      exact ⟨y,he⟩)),show S.card = Fintype.card l from (Finset.card_image_of_injective Finset.univ (f:=fun x => e x) e.injective).trans Finset.card_univ,
    show p.natDegree = Fintype.card l from FiniteField.X_pow_card_sub_X_natDegree_eq M Fintype.one_lt_card] at h'
  omega

variable (W : WeierstrassCurve k)
theorem residue_trace_lift (h : Module.finrank k l = 2) (Q : (W⁄M).toAffine.Point)
    (hQ : Affine.Point.map (W':=W.toAffine) σ (Affine.Point.map (W':=W.toAffine) σ Q) = Q) :
    ∃ P : (W⁄l).toAffine.Point, Affine.Point.map (W':=W.toAffine) e P = Q := by
  cases Q with
  | zero => exact ⟨0,rfl⟩
  | some x y hxy =>
    have he := Affine.Point.some.inj hQ
    obtain ⟨a,ha⟩ := residue_trace_fixed e h x he.1
    obtain ⟨b,hb⟩ := residue_trace_fixed e h y he.2
    have hab : (W⁄l).toAffine.Nonsingular a b := by
      apply (W.toAffine.baseChange_nonsingular e.injective a b).mp
      rw [ha,hb]
      exact hxy
    exact ⟨.some a b hab,Affine.Point.some.injEq .. |>.mpr ⟨ha,hb⟩⟩

theorem residue_trace_sum [FiniteDimensional k l] [IsGalois k l] (h : Module.finrank k l = 2)
    (P : (W⁄l).toAffine.Point) :
    finiteExtensionTrace W P = P + finiteExtensionGaloisMap W (FiniteField.frobeniusAlgEquivOfAlgebraic k l) P := by
  let g := FiniteField.frobeniusAlgEquivOfAlgebraic k l
  have hg : g ≠ 1 := by
    intro he
    have ho := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k l
    rw [h,show FiniteField.frobeniusAlgEquivOfAlgebraic k l = 1 from he,orderOf_one] at ho
    contradiction
  have hs : (Finset.univ : Finset (l ≃ₐ[k] l)) = {1,g} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,←Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,h,
      Finset.card_pair hg.symm]
  rw [finiteExtensionTrace,AddMonoidHom.finsetSum_apply,hs,Finset.sum_pair hg.symm]
  exact congrArg (· + finiteExtensionGaloisMap W g P) (by
    change Affine.Point.map (W':=W.toAffine) (AlgHom.id k l) P = P
    exact Affine.Point.map_id P)

theorem residue_trace_surjective [FiniteDimensional k l] [IsGalois k l]
    [W.IsShortNF] [W.IsElliptic] (h : Module.finrank k l = 2) (h₂ : (2:k) ≠ 0) :
    Function.Surjective (ellipticNorm (L:=l) W) := by
  let j : l →ₐ[k] M := IsAlgClosed.lift
  let g := FiniteField.frobeniusAlgEquivOfAlgebraic k l
  have hg : j.comp g.toAlgHom = (σ).comp j := by
    ext x
    change j (x ^ Fintype.card k) = j x ^ Fintype.card k
    rw [map_pow]
  intro P
  obtain ⟨Q,hQ,hQ'⟩ := residue_trace_geometric W h₂ P
  obtain ⟨U,hU⟩ := residue_trace_lift j W h Q hQ'
  refine ⟨U,?_⟩
  apply finiteExtensionPointMap_injective (L:=l) W
  apply Affine.Point.map_injective (W':=W.toAffine) j
  rw [ellipticNorm_map,residue_trace_sum W h,map_add,hU]
  unfold finiteExtensionGaloisMap finiteExtensionPointMap
  rw [Affine.Point.map_map,hg,←Affine.Point.map_map,hU,hQ]
  exact (Affine.Point.map_baseChange (W':=W.toAffine) j P).symm

end SelmerRank.HigherRecord

