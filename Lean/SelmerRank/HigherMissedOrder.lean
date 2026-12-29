import SelmerRank.HigherMissedWindow
import SelmerRank.HigherSmallOrder

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized
variable {K : Type} [Field K] [NumberField K] (hC : LocalConductorInput K)
    (U : ℝ → IsoClass K → ℝ) (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K))
    (b X Z : ℝ)

section Four
open QuadricWeilGroup
attribute [local instance] QuadricAdelicAction.action

theorem compressed_four (p : Pair K) (y : Fin 20 → K)
    (h : rationalTorsionException 4 (pairClass p) ∨ p ∈ omitted hC 4 U c S b X Z ∨
      ∃ a : SelmerClasses (shortCurve p) 4, addOrderOf a ≠ 4 ∧
        ∃ r : TorsionCocycle (shortCurve p) 4, cocycleClass r = a.val ∧
          ∃ t, Transporter (actualTranslationFour (shortCurve p)) r y t) :
    rationalTorsionException 4 (pairClass p) ∨ p ∈ omitted hC 4 U c S b X Z ∨
      (resolvent y).projectiveRoots.Nonempty := by
  by_cases hn : rationalTorsionException 4 (pairClass p)
  · exact Or.inl hn
  rcases h.resolve_left hn with h|⟨a,ha,r,hr,t,ht⟩
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr (small_pencil p a ha hn r hr y t ht))

end Four

section Five
open PfaffianWeilGroup
attribute [local instance] PfaffianAdelicAction.action

theorem compressed_five (p : Pair K) (y : Fin 50 → K)
    (h : rationalTorsionException 5 (pairClass p) ∨ p ∈ omitted hC 5 U c S b X Z ∨
      ∃ a : SelmerClasses (shortCurve p) 5, addOrderOf a ≠ 5 ∧
        ∃ r : TorsionCocycle (shortCurve p) 5, cocycleClass r = a.val ∧
          ∃ t, Transporter (actualTranslationFive (shortCurve p)) r y t) :
    rationalTorsionException 5 (pairClass p) ∨ p ∈ omitted hC 5 U c S b X Z ∨
      y ∈ MulAction.orbit (GroupFive K) (sectionFive ![p.val.1,p.val.2]) := by
  by_cases hn : rationalTorsionException 5 (pairClass p)
  · exact Or.inl hn
  rcases h.resolve_left hn with h|⟨a,ha,r,hr,t,ht⟩
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr (small_section p a ha r hr y t ht))

end Five

end SelmerRank.HigherRecord
