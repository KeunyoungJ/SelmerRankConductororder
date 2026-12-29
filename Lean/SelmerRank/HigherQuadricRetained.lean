import SelmerRank.HigherQuadricKummer
import SelmerRank.HigherPencilWitness
import SelmerRank.HigherLayeredUpperFour

/-! Retained degree-four classes represented by actual transporters
give the rational orbit and stabilizer constraints. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open NumberField WeierstrassCurve MulAction
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HigherLocalModels QuadricWeilGroup QuarticPoint QuarticArchChart
attribute [local instance] QuadricAdelicAction.action
variable {K : Type} [Field K] [NumberField K]
local notation "L" => AlgebraicClosure K

theorem rational_invariants_four (p : Pair K) (c : TorsionCocycle (shortCurve p) 4)
    (x : Fin 20 → K) (t : GroupFour L) (ht : Transporter (actualTranslationFour (shortCurve p)) c x t) :
    invFour x 0 = p.val.1 ∧ invFour x 1 = p.val.2 := by
  have hz : algebraMap K L ∘ invFour x = pencilBase p := by
    rw [←invariant_four_map]
    have h : t • sectionFour (pencilBase p) = algebraMap K L ∘ x := ht.1
    rw [←h]
    change invFour ((WeilPairAction.four L).act t (sectionFour (pencilBase p))) = _
    rw [invFour_act,invFour_section]
  exact ⟨(algebraMap K L).injective (congrFun hz 0),(algebraMap K L).injective (congrFun hz 1)⟩

theorem rational_exact_four (p : Pair K) (c : TorsionCocycle (shortCurve p) 4)
    (hc : 2 • cocycleClass c ≠ 0) (x : Fin 20 → K) (t : GroupFour L)
    (ht : Transporter (actualTranslationFour (shortCurve p)) c x t) : exactFour x := by
  have hz := rational_invariants_four p c x t ht
  have hx : regular (invFour x) := by
    rw [regular,hz.1,hz.2]
    exact p.property
  exact pencil_exact p (actualTranslationFour (shortCurve p)) rfl (fun _ => rfl) (fun _ => rfl) c hc x hx t ht

variable (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (T : ClassGroup (𝓞 K) → Finset (FinitePrime K))

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel CoverFour.finite
attribute [local instance 2000] archActionFour
open QuadricAdelicAction CubicWeilUnfold HigherWeilLattice

def RetainedWithTransportFour (b : ℝ) :=
  ∀ c X Z, 0 < X → 2 ≤ Z →
    let I := Retained hC 4 U c (T c) b X Z
    ∃ x : I → Fin 20 → K,
      (∀ i, ∃ t : GroupFour L, Transporter (actualTranslationFour (shortCurve i.1.val))
        (retainedCocycle 4 hC U c (T c) b X Z i) (x i) t) ∧
      (∀ i, invFour (x i) 0 = i.1.val.val.1 ∧ invFour (x i) 1 = i.1.val.val.2) ∧
      (∀ i v, solubleFour (WeilPairAdmissible.model (x i) v)) ∧
      (∀ i v, ∃ g : GroupFour (LocalField v), localVectorIntegral v (g • WeilPairAdmissible.model (x i) v)) ∧
      (∀ i, exactFour (x i)) ∧
      (∀ i j, x i ∈ MulAction.orbit (GroupFour K) (x j) → i = j) ∧
      (∀ i, Nat.card (stabilizer (GroupFour K) (x i)) = 1) ∧
      ∀ i, ∃ s : BranchFour K, mixedPair (archPairOf i.1.val) ∈ tupleBase s.1 ∧
          let r := sectionAt (sectionsFour s.1 s.2) (archPairOf i.1.val)
        (branchCount s.1 ≤ Nat.card (stabilizer (QuadricWeilBeta.Arch K) r)) ∧
        ∃ g : QuadricWeilBeta.Arch K, g • r = embed (x i)

theorem retained_ht_four (b : ℝ)
    (h : ∀ c X Z, 0 < X → 2 ≤ Z →
      ∀ i : Retained hC 4 U c (T c) b X Z,
        ∃ (x : Fin 20 → K) (t : GroupFour L),
          Transporter (actualTranslationFour (shortCurve i.1.val))
            (retainedCocycle 4 hC U c (T c) b X Z i) x t ∧
          (∀ v, solubleFour (WeilPairAdmissible.model x v)) ∧
          (∀ v, ∃ g : GroupFour (LocalField v), localVectorIntegral v (g • WeilPairAdmissible.model x v)) ∧
          ∃ s : BranchFour K, mixedPair (archPairOf i.1.val) ∈ tupleBase s.1 ∧
            let r := sectionAt (sectionsFour s.1 s.2) (archPairOf i.1.val)
            (branchCount s.1 ≤ Nat.card (stabilizer (QuadricWeilBeta.Arch K) r)) ∧
            ∃ g : QuadricWeilBeta.Arch K, g • r = embed x) :
    RetainedWithTransportFour hC U T b := by
  intro c X Z hX hZ
  choose x t ht hsol hi ha using h c X Z hX hZ
  have hx i := rational_invariants_four _ _ _ _ (ht i)
  have ho := retained_orbits_kept hC 4 U c (T c) b X Z
    (fun p => actualTranslationFour (shortCurve p.val)) invFour
    (fun g y => invFour_act g y) x hx (fun i => ⟨t i,ht i⟩)
  exact ⟨x,fun i => ⟨t i,ht i⟩,hx,hsol,hi,fun i => rational_exact_four _ _ (retained_nonzero 4 hC U c (T c) b X Z i 2 (by decide))
    _ _ (ht i),ho.1,ho.2,ha⟩

theorem retained_transport_four (b : ℝ)
    (h : ∀ c X Z, 0 < X → 2 ≤ Z →
      ∀ i : Retained hC 4 U c (T c) b X Z,
        ∃ (x : Fin 20 → K) (t : GroupFour L),
          Transporter (actualTranslationFour (shortCurve i.1.val))
            (retainedCocycle 4 hC U c (T c) b X Z i) x t ∧
          (∀ v, solubleFour (WeilPairAdmissible.model x v)) ∧
          (∀ v, ∃ g : GroupFour (LocalField v), localVectorIntegral v (g • WeilPairAdmissible.model x v)) ∧
          ∃ s : BranchFour K, mixedPair (archPairOf i.1.val) ∈ tupleBase s.1 ∧
            let r := sectionAt (sectionsFour s.1 s.2) (archPairOf i.1.val)
            (branchCount s.1 ≤ Nat.card (stabilizer (QuadricWeilBeta.Arch K) r)) ∧
            ∃ g : QuadricWeilBeta.Arch K, g • r = embed x) :
    RetainedModelsFour hC U T b := by
  intro c X Z hX hZ
  obtain ⟨x, _, rest⟩ := retained_ht_four hC U T b h c X Z hX hZ
  exact ⟨x, rest⟩

end SelmerRank.HigherRecord
