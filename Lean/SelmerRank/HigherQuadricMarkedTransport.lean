import SelmerRank.HigherQuadricQuadruple
import SelmerRank.HigherQuadricArchClass

/-! The marked model is in the Kummer orbit of the given
soluble model, including at a division point of the origin. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open QuadricWeilGroup HigherWeilNormalized HigherLocalModels
attribute [local instance] QuadricAdelicAction.action
variable {F E : Type} [Field F] [Field E]

theorem marked_quadric_map (φ : F →+* E) (A p q : F) :
    φ ∘ markedQuadric A p q = markedQuadric (φ A) (φ p) (φ q) := by
  funext i
  fin_cases i <;> simp [markedQuadric,map_ofNat]

variable [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
local notation "L" => AlgebraicClosure F
local notation "V" => (W⁄L)
local notation "D" => actualTranslationFour W

def markedModel : W.toAffine.Point → Fin 20 → F
  | .zero => SectionKernel.quadricSection W.a₄ W.a₆
  | .some p q _ => markedQuadric W.a₄ p q

theorem marked_model_witness (P : W.toAffine.Point) (Q : GeometricPoints W)
    (hQ : 4 • Q = rationalPointMap W P) :
    ∃ (t : GroupFour L) (u : Fin 4 → F),
      t • (D).v = (D).base (markedModel W P) ∧
      MovesFour t (quadricPoint V (-Q)) (algebraMap F L ∘ u) := by
  cases P with
  | zero =>
    let b : GeometricTorsion W 4 := ⟨Q,hQ.trans (map_zero _)⟩
    have ht := quadric_rho_motion V b (-Q)
    rw [show b.val = Q from rfl,add_neg_cancel] at ht
    refine ⟨(quadricRho V b).val,![0,0,0,1],?_,?_⟩
    · change _ = algebraMap F L ∘ SectionKernel.quadricSection W.a₄ W.a₆
      exact (quadricRho V b).property.trans (quadricSection_map (algebraMap F L) W.a₄ W.a₆).symm
    · rw [show algebraMap F L ∘ ![0,0,0,1] = quadricPoint V 0 from by
        funext i
        fin_cases i <;> simp [quadricPoint]]
      exact ht
  | some p q h =>
    have hne : 4 • Q ≠ 0 := by
      rw [hQ]
      exact fun e => Affine.Point.some_ne_zero h (rationalPointMap_injective W (e.trans (map_zero _).symm))
    obtain ⟨p',q',h',he,t,ht,hm⟩ := marked_quadruple V Q hne
    have e := he.symm.trans hQ
    change Affine.Point.some p' q' h' = Affine.Point.some (algebraMap F L p) (algebraMap F L q) _ at e
    obtain ⟨ep,eq⟩ := Affine.Point.some.inj e
    refine ⟨t,![0,0,1,0],?_,?_⟩
    · change _ = algebraMap F L ∘ markedQuadric W.a₄ p q
      rw [marked_quadric_map]
      exact ht.trans (by rw [ep,eq];rfl)
    · rw [show algebraMap F L ∘ ![0,0,1,0] = ![0,0,1,0] from by funext i; fin_cases i <;> simp]
      exact hm

theorem marked_model_transporter (P : W.toAffine.Point) (Q : GeometricPoints W)
    (hQ : 4 • Q = rationalPointMap W P) :
    ∃ t : GroupFour L, Transporter D (kummerCocycle W P Q hQ) (markedModel W P) t := by
  obtain ⟨t,u,ht,hu⟩ := marked_model_witness W P Q hQ
  refine ⟨t,ht,fun σ => ?_⟩
  obtain ⟨b,hb,e⟩ := quadric_point_twist W _ _ _ ht _ hu σ
  rw [neg_neg] at hb
  exact e.trans (congrArg (fun y => t * ((D).ρ y).val) (Subtype.ext hb))

theorem marked_model_orbit (x : Fin 20 → F) (hs : solubleFour x)
    (hz : invFour x 0 = W.a₄) (hy : invFour x 1 = W.a₆) :
    ∃ P : W.toAffine.Point, ∃ g : GroupFour F, g • x = markedModel W P := by
  obtain ⟨P,Q,hQ,t,ht⟩ := quadric_kummer_invariants W x hs hz hy
  obtain ⟨t',ht'⟩ := marked_model_transporter W P Q hQ
  obtain ⟨e⟩ := transport_hom D translation_base_injective
    (translation_four_fixed _ (quadricTranslations W)) _ _ _ _ _ _ ht ht'
  let g := e.symm ⟨0,by rw [sub_self,nsmul_zero]⟩
  exact ⟨P,g.val,g.property⟩

end SelmerRank.HigherSiegel
