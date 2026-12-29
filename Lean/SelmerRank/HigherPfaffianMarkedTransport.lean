import SelmerRank.HigherPfaffianMarkedLift
import SelmerRank.HigherPfaffianKummer

/-! The quintic marked model in a Kummer orbit. A point killed
by three or four already has a rational fifth part. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open PfaffianWeilGroup HigherWeilNormalized HigherLocalModels
attribute [local instance] PfaffianAdelicAction.action
variable {F E : Type} [Field F] [Field E]

theorem marked_pfaffian_map (φ : F →+* E) (A p q : F) :
    φ ∘ markedPfaffian A p q = markedPfaffian (φ A) (φ p) (φ q) := by
  funext i
  fin_cases i <;> simp [markedPfaffian]

variable [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
local notation "L" => AlgebraicClosure F
local notation "V" => (W⁄L)
local notation "D" => actualTranslationFive W

def markedModelFive (P : W.toAffine.Point) : Fin 50 → F :=
  if 3 • P = 0 ∨ 4 • P = 0 then SectionKernel.pfaffianSection W.a₄ W.a₆ else
    match P with
    | .zero => SectionKernel.pfaffianSection W.a₄ W.a₆
    | .some p q _ => markedPfaffian W.a₄ p q

theorem marked_five_witness (P : W.toAffine.Point) (Q : GeometricPoints W)
    (hQ : 5 • Q = rationalPointMap W P) :
    ∃ (t : GroupFive L) (u : Fin 5 → F),
      t • (D).v = (D).base (markedModelFive W P) ∧
      MovesFive t (pfaffianPoint V (-Q)) (algebraMap F L ∘ u) := by
  by_cases h : 3 • P = 0 ∨ 4 • P = 0
  · obtain ⟨R,hR⟩ : ∃ R : W.toAffine.Point, 5 • R = P := by
      rcases h with h₃ | h₄
      · refine ⟨-P,?_⟩
        rw [smul_neg,show (5:ℕ)=3+2 by rfl,add_nsmul,h₃,zero_add]
        have e : 2 • P = -P := by
          rw [←add_eq_zero_iff_eq_neg]
          rw [show (3:ℕ)=2+1 by rfl,add_nsmul,one_nsmul] at h₃
          exact h₃
        rw [e,neg_neg]
      · exact ⟨P,by rw [show (5:ℕ)=4+1 by rfl,add_nsmul,h₄,one_nsmul,zero_add]⟩
    let b : GeometricTorsion W 5 := ⟨Q-rationalPointMap W R,by
      rw [nsmul_sub,hQ,←map_nsmul,hR,sub_self]⟩
    have ht := pfaffian_rho_motion V b (-Q)
    rw [show b.val + -Q = rationalPointMap W (-R) by
      rw [map_neg]
      change Q-rationalPointMap W R + -Q = _
      abel] at ht
    refine ⟨(pfaffianRho V b).val,pfaffianPoint W (-R),?_,?_⟩
    · unfold markedModelFive
      rw [ite_eq_left h]
      change _ = algebraMap F L ∘ SectionKernel.pfaffianSection W.a₄ W.a₆
      exact (pfaffianRho V b).property.trans (pfaffianSection_map (algebraMap F L) W.a₄ W.a₆).symm
    · have e : algebraMap F L ∘ pfaffianPoint W (-R) = pfaffianPoint V (rationalPointMap W (-R)) := by
        cases -R with
        | zero =>
          rw [show rationalPointMap W .zero = 0 from map_zero _]
          funext i; fin_cases i <;> simp [pfaffianPoint]
        | some p q h =>
          change _ = pfaffianPoint V (.some (algebraMap F L p) (algebraMap F L q) _)
          funext i; fin_cases i <;> simp [pfaffianPoint]
      rw [e]
      exact ht
  · have hn (n : ℕ) (hn : n • P ≠ 0) : n • Q ≠ 0 := by
      intro e
      apply hn
      apply rationalPointMap_injective W
      rw [map_nsmul,←hQ,←mul_nsmul,mul_comm,mul_nsmul,e,nsmul_zero,map_zero]
    have h₃ : 3 • P ≠ 0 := fun e => h (.inl e)
    have h₄ : 4 • P ≠ 0 := fun e => h (.inr e)
    have h₅ : 5 • Q ≠ 0 := by
      rw [hQ]
      exact fun e => h₃ (by rw [rationalPointMap_injective W (e.trans (map_zero _).symm),nsmul_zero])
    obtain ⟨p',q',h',he,t,ht,hm⟩ := marked_pfaffian_quintuple V Q (hn 3 h₃) (hn 4 h₄) h₅
    have e := he.symm.trans hQ
    unfold markedModelFive
    rw [ite_eq_right h]
    cases P with
    | zero => exact (h₃ (nsmul_zero _)).elim
    | some p q hp =>
      change Affine.Point.some p' q' h' = Affine.Point.some (algebraMap F L p) (algebraMap F L q) _ at e
      obtain ⟨ep,eq⟩ := Affine.Point.some.inj e
      refine ⟨t,![0,0,0,1,0],?_,?_⟩
      · change _ = algebraMap F L ∘ markedPfaffian W.a₄ p q
        rw [marked_pfaffian_map]
        exact ht.trans (by rw [ep,eq];rfl)
      · rw [show algebraMap F L ∘ ![0,0,0,1,0] = ![0,0,0,1,0] from by funext i; fin_cases i <;> simp]
        exact hm

theorem marked_five_transporter (P : W.toAffine.Point) (Q : GeometricPoints W)
    (hQ : 5 • Q = rationalPointMap W P) :
    ∃ t : GroupFive L, Transporter D (kummerCocycle W P Q hQ) (markedModelFive W P) t := by
  obtain ⟨t,u,ht,hu⟩ := marked_five_witness W P Q hQ
  refine ⟨t,ht,fun σ => ?_⟩
  obtain ⟨b,hb,e⟩ := pfaffian_point_twist W _ _ _ ht _ hu σ
  rw [neg_neg] at hb
  exact e.trans (congrArg (fun y => t * ((D).ρ y).val) (Subtype.ext hb))

theorem marked_five_orbit (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit)
    (x : Fin 50 → F) (hs : solubleFive x)
    (hz : invFive hD N₀ x 0 = W.a₄) (hy : invFive hD N₀ x 1 = W.a₆) :
    ∃ P : W.toAffine.Point, ∃ g : GroupFive F, g • x = markedModelFive W P := by
  obtain ⟨P,Q,hQ,t,ht⟩ := pfaffian_kummer_invariants W hInv hD N₀ hB x hs hz hy
  obtain ⟨t',ht'⟩ := marked_five_transporter W P Q hQ
  obtain ⟨e⟩ := transport_hom D translation_base_injective
    (translation_five_fixed _ (pfaffianTranslations W)) _ _ _ _ _ _ ht ht'
  let g := e.symm ⟨0,by rw [sub_self,nsmul_zero]⟩
  exact ⟨P,g.val,g.property⟩

end SelmerRank.HigherSiegel
