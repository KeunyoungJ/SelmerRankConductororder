import SelmerRank.HigherSectionImage
import SelmerRank.QuadricInvariantFiber
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open MvPolynomial Matrix
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

theorem quadricInvariantPair_eval (a : Fin 20→R) :
    let f := quadricResolventQuartic (quadricCoordinates a).1 (quadricCoordinates a).2
    quadricDeltaStarInvariantPair.evalA a=-27*f.I ∧
      quadricDeltaStarInvariantPair.evalB a=-27*f.J := by
  let φ := eval₂Hom (Int.castRingHom R) a
  let f := quadricResolventQuartic (quadricCoordinates (MvPolynomial.X : Fin 20→MvPolynomial (Fin 20) ℤ)).1
    (quadricCoordinates (MvPolynomial.X : Fin 20→MvPolynomial (Fin 20) ℤ)).2
  have hf : f.map φ=quadricResolventQuartic (quadricCoordinates a).1 (quadricCoordinates a).2 := by
    unfold f
    rw [quadricResolventQuartic_map]
    have h := quadricCoordinates_map (MvPolynomial.X : Fin 20→MvPolynomial (Fin 20) ℤ) φ
    have ha : (fun i=>φ (MvPolynomial.X i))=a := funext (fun i=>eval₂Hom_X' _ _ _)
    rw [ha] at h
    rw [h]
  dsimp only
  rw [←hf]
  constructor
  · unfold IntegralInvariantDiscriminant.evalA
    rw [←eval₂_eq_eval_map]
    change φ (-27*f.I)=-27*(f.map φ).I
    simp [BinaryQuartic.I,BinaryQuartic.map,map_ofNat]
  · unfold IntegralInvariantDiscriminant.evalB
    rw [←eval₂_eq_eval_map]
    change φ (-27*f.J)=-27*(f.map φ).J
    simp [BinaryQuartic.J,BinaryQuartic.map,map_ofNat]

theorem quadricSLChart_invariant_charZero {F : Type} [Field F] [CharZero F]
    (a : Fin 20→F) (t : Fin 18→F) :
    let b := fun i=>eval t (quadricSLChart a i)
    quadricDeltaStarInvariantPair.evalA b=quadricDeltaStarInvariantPair.evalA a ∧
      quadricDeltaStarInvariantPair.evalB b=quadricDeltaStarInvariantPair.evalB a := by
  let g := slChart (Finset.univ (α:=SLChartIndex 1)).toList
    (fun j=>t (quadricChartIndex (Sum.inl j)))
  let h := slChart (Finset.univ (α:=SLChartIndex 3)).toList
    (fun j=>t (quadricChartIndex (Sum.inr j)))
  let b := quadricVectorTransform a g h
  have hb : (fun i=>eval t (quadricSLChart a i))=b := by
    funext i
    have he := quadricSLChart_action (RingHom.id F) a t i
    simpa only [MvPolynomial.map_id,RingHom.id_apply] using he
  have hg : g.det=1 := slChart_det _ _
  have hh : h.det=1 := slChart_det _ _
  have he : quadricCoordinates b=
      quadricPairTransform (quadricCoordinates a).1 (quadricCoordinates a).2 g.transpose h := by
    change (quadricTensor b 0,quadricTensor b 1)=
      quadricPairTransform (quadricTensor a 0) (quadricTensor a 1) g.transpose h
    rw [matrixSpanTransform_quadric (quadricTensor a) g h,quadricVectorTransform_tensor]
  have hi := quadricPairTransform_invariants (quadricCoordinates a).1 (quadricCoordinates a).2
    g.transpose h (by rw [det_transpose,hg,hh,one_mul])
  dsimp only
  rw [hb,(quadricInvariantPair_eval b).1,(quadricInvariantPair_eval a).1,
    (quadricInvariantPair_eval b).2,(quadricInvariantPair_eval a).2,he,hi.1,hi.2]
  exact ⟨rfl,rfl⟩

/-- Invariance on the actual chart over every coefficient ring.
Prove the identity in a characteristic-zero fraction field and then
specialize the integral polynomial identity. -/
theorem quadricSLChart_invariant (a : Fin 20→R) (t : Fin 18→R) :
    let b := fun i=>eval t (quadricSLChart a i)
    quadricDeltaStarInvariantPair.evalA b=quadricDeltaStarInvariantPair.evalA a ∧
      quadricDeltaStarInvariantPair.evalB b=quadricDeltaStarInvariantPair.evalB a := by
  let U := MvPolynomial (Fin 18⊕Fin 20) ℤ
  let F := FractionRing U
  let φ : U→+*F := algebraMap U F
  let x : Fin 20→U := fun i=>X (Sum.inr i)
  let s : Fin 18→U := fun i=>X (Sum.inl i)
  let y : Fin 20→U := fun i=>eval s (quadricSLChart x i)
  have hφ (i : Fin 20) : φ (y i)=eval (fun j=>φ (s j)) (quadricSLChart (fun j=>φ (x j)) i) := by
    dsimp [y]
    rw [MvPolynomial.map_eval,quadricSLChart_coeff_map]
    rfl
  have he := quadricSLChart_invariant_charZero (fun i=>φ (x i)) (fun i=>φ (s i))
  simp_rw [←hφ] at he
  have hA : quadricDeltaStarInvariantPair.evalA y=quadricDeltaStarInvariantPair.evalA x := by
    apply IsFractionRing.injective U F
    rw [quadricDeltaStarInvariantPair.evalA_map φ y,quadricDeltaStarInvariantPair.evalA_map φ x]
    exact he.1
  have hB : quadricDeltaStarInvariantPair.evalB y=quadricDeltaStarInvariantPair.evalB x := by
    apply IsFractionRing.injective U F
    rw [quadricDeltaStarInvariantPair.evalB_map φ y,quadricDeltaStarInvariantPair.evalB_map φ x]
    exact he.2
  let ψ : U→+*R := eval₂Hom (Int.castRingHom R) (Sum.elim t a)
  have hψx (i : Fin 20) : ψ (x i)=a i := by exact eval₂Hom_X' _ _ _
  have hψs (i : Fin 18) : ψ (s i)=t i := by exact eval₂Hom_X' _ _ _
  have hψy (i : Fin 20) : ψ (y i)=eval t (quadricSLChart a i) := by
    dsimp [y]
    rw [MvPolynomial.map_eval,quadricSLChart_coeff_map]
    simp only [Function.comp_def,hψx,hψs]
  have hA' := congrArg ψ hA
  have hB' := congrArg ψ hB
  simp_rw [quadricDeltaStarInvariantPair.evalA_map,hψx,hψy] at hA'
  simp_rw [quadricDeltaStarInvariantPair.evalB_map,hψx,hψy] at hB'
  exact ⟨hA',hB'⟩

end SelmerRank
