import SelmerRank.HigherQuadricArrival
import SelmerRank.HigherPfaffianArrival
import SelmerRank.HigherLocalComparison

/-! Marked rational models for every point of a fixed local elliptic
curve. The full local mass uses surjectivity as well as the orbit bound. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField Matrix WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherLocalComparison HigherWeilNormalized HigherLocalModels WeilPairAction
open QuadricWeilGroup PfaffianWeilGroup
attribute [local instance] QuadricAdelicAction.action PfaffianAdelicAction.action

section Fields
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

omit [W.IsShortNF] [W.IsElliptic] in
theorem marked_four_soluble (P : W.toAffine.Point) : solubleFour (markedModel W P) := by
  cases P with
  | zero => exact quadric_section_soluble ![W.a₄,W.a₆]
  | some p q hp =>
    refine ⟨![0,0,1,0],by simp,fun i => ?_⟩
    fin_cases i <;> simp [markedModel,markedQuadric,quadricTensor,quadricCoordinates,
      dotProduct,mulVec,Fin.sum_univ_four]

omit [W.IsShortNF] [W.IsElliptic] in
theorem marked_five_soluble (P : W.toAffine.Point) : solubleFive (markedModelFive W P) := by
  unfold markedModelFive
  split
  · exact pfaffian_section_soluble ![W.a₄,W.a₆]
  cases P with
  | zero => exact pfaffian_section_soluble ![W.a₄,W.a₆]
  | some p q hp =>
    refine ⟨![0,0,0,1,0],by simp,?_⟩
    change pfaffianCurvePoint (pfaffianCoordinateModel (markedPfaffian W.a₄ p q)) _
    unfold pfaffianCurvePoint
    rw [show pfaffianEvaluation _ _ = _ from marked_pfaffian_form W.a₄ p q ![0,0,0,1,0]]
    simp [pfaffianFour,markedSkew]


theorem marked_four_transport (P : W.toAffine.Point) :
    ∃ (Q : GeometricPoints W) (h : 4 • Q = rationalPointMap W P) (t : GroupFour (AlgebraicClosure F)),
      Transporter (actualTranslationFour W) (kummerCocycle W P Q h) (markedModel W P) t := by
  obtain ⟨Q,h⟩ := divisionPoint_twoPower W 2 P
  obtain ⟨t,ht⟩ := marked_model_transporter W P Q h
  exact ⟨Q,h,t,ht⟩

theorem marked_five_transport (P : W.toAffine.Point) :
    ∃ (Q : GeometricPoints W) (h : 5 • Q = rationalPointMap W P) (t : GroupFive (AlgebraicClosure F)),
      Transporter (actualTranslationFive W) (kummerCocycle W P Q h) (markedModelFive W P) t := by
  obtain ⟨Q,h⟩ := shortFiveMultiplication_surjective (W⁄(AlgebraicClosure F)) (rationalPointMap W P)
  obtain ⟨t,ht⟩ := marked_five_transporter W P Q h
  exact ⟨Q,h,t,ht⟩

end Fields


variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "Z" => Fin 2 → F
local instance markedLocalChar : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem marked_base_integral (b : ℕ) (z : Z) (hz : z ∈ quarticLocalInvariantBase v b) :
    localValuation v (z 0) ≤ 1 ∧ localValuation v (z 1) ≤ 1 := by
  have h : ∀ n : ℕ, residueThreshold n ≤ 1 := fun n =>
    (residueThreshold_antitone (Nat.zero_le n)).trans_eq (by simp [residueThreshold])
  exact ⟨hz.1.1.1.trans (h _),hz.1.1.2.trans (h _)⟩

theorem marked_four_invariant (z : Z) (hz : regular z)
    (P : (quarticLocalShortCurve v z).toAffine.Point) :
    invFour (markedModel (quarticLocalShortCurve v z) P) = z := by
  let := quarticLocalShortCurve_elliptic v z hz
  let W := quarticLocalShortCurve v z
  let φ := algebraMap F (AlgebraicClosure F)
  obtain ⟨Q,hQ,t,ht⟩ := marked_four_transport W P
  have h : φ ∘ invFour (markedModel W P) = φ ∘ z := by
    rw [←invariant_four_map]
    have e : (four _).act t (sectionFour (φ ∘ z)) = φ ∘ markedModel W P := ht.1
    rw [←e,invFour_act,invFour_section]
  exact funext fun i => φ.injective (congrFun h i)

theorem marked_five_invariant (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (z : Z) (hz : regular z) (P : (quarticLocalShortCurve v z).toAffine.Point) :
    invFive hD N₀ (markedModelFive (quarticLocalShortCurve v z) P) = z := by
  let := quarticLocalShortCurve_elliptic v z hz
  let W := quarticLocalShortCurve v z
  obtain ⟨Q,hQ,t,ht⟩ := marked_five_transport W P
  let φ := algebraMap F (AlgebraicClosure F)
  have h : φ ∘ invFive hD N₀ (markedModelFive W P) = φ ∘ z := by
    rw [←invariant_five_map]
    have e : (five _).act t (sectionFive (φ ∘ z)) = φ ∘ markedModelFive W P := ht.1
    rw [←e,invFive_act hInv hD N₀,invFive_section]
  exact funext fun i => φ.injective (congrFun h i)


theorem marked_four_local (b : ℕ) (z : Z) (hz : z ∈ quarticLocalInvariantBase v b) :
    letI := quarticLocalShortCurve_elliptic v z hz.2
    Nonempty (Marked v (four F) invFour (saturated v (four F) invFour solubleFour b) 4 z
      (quarticLocalShortCurve v z).toAffine.Point) := by
  let := quarticLocalShortCurve_elliptic v z hz.2
  let W := quarticLocalShortCurve v z
  refine ⟨⟨markedModel W,?_,?_,?_⟩⟩
  · intro P
    have he := marked_four_invariant v z hz.2 P
    have hs := marked_four_soluble W P
    obtain ⟨ha,hb⟩ := marked_base_integral v b z hz
    refine ⟨⟨he ▸ hz,hs,?_⟩,he⟩
    exact quadric_integral_arrival v _ hs (he ▸ hz.2) (by rw [he]; exact ha) (by rw [he]; exact hb)
  · intro x hx he
    obtain ⟨P,g,hg⟩ := marked_model_orbit W x hx.2.1 (congrFun he 0) (congrFun he 1)
    exact ⟨P,g⁻¹,by rw [←hg]; exact inv_smul_smul g x⟩
  · intro P Q
    obtain ⟨A,ha,t,ht⟩ := marked_four_transport W P
    obtain ⟨B,hb,u,hu⟩ := marked_four_transport W Q
    exact transport_hom (actualTranslationFour W) translation_base_injective
      (translation_four_fixed _ (quadricTranslations W)) P Q A B ha hb ht hu


theorem marked_five_local (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (hB : BhargavaHoPfaffianOrbit) (b : ℕ) (z : Z) (hz : z ∈ quarticLocalInvariantBase v b) :
    letI := quarticLocalShortCurve_elliptic v z hz.2
    Nonempty (Marked v (five F) (invFive hD N₀)
      (saturated v (five F) (invFive hD N₀) solubleFive b) 5 z
      (quarticLocalShortCurve v z).toAffine.Point) := by
  let := quarticLocalShortCurve_elliptic v z hz.2
  let W := quarticLocalShortCurve v z
  refine ⟨⟨markedModelFive W,?_,?_,?_⟩⟩
  · intro P
    have he := marked_five_invariant v hInv hD N₀ z hz.2 P
    have hs := marked_five_soluble W P
    obtain ⟨ha,hb⟩ := marked_base_integral v b z hz
    refine ⟨⟨he ▸ hz,hs,?_⟩,he⟩
    exact pfaffian_integral_arrival hInv hD N₀ hB v _ hs (he ▸ hz.2) (by rw [he]; exact ha) (by rw [he]; exact hb)
  · intro x hx he
    obtain ⟨P,g,hg⟩ := marked_five_orbit W hInv hD N₀ hB x hx.2.1 (congrFun he 0) (congrFun he 1)
    exact ⟨P,g⁻¹,by rw [←hg]; exact inv_smul_smul g x⟩
  · intro P Q
    obtain ⟨A,ha,t,ht⟩ := marked_five_transport W P
    obtain ⟨B,hb,u,hu⟩ := marked_five_transport W Q
    exact transport_hom (actualTranslationFive W) translation_base_injective
      (translation_five_fixed _ (pfaffianTranslations W)) P Q A B ha hb ht hu

end SelmerRank.HigherRecord
