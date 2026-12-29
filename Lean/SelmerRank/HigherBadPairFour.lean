import SelmerRank.HigherBadCountFour

/-! The fixed-pair estimate applies to the intersection of the
exceptional pairs with the given shell. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant QuarticPoint
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
variable {K : Type} [Field K] [NumberField K]
    (c : ClassGroup (𝓞 K)) {d : ℕ} {β η : ℝ}

theorem bad_pairs_four (q : Class K) (u : 𝓞 K) (hu : (u:K) ≠ 0) (A : ℝ)
    (hO : ∀ (p : Pair K) (P : (Fin 20 → K) → Prop) (Z L : ℝ), 0 < Z → 0 ≤ L →
      (∀ x, P x → integralFour q x ∧ invFour x 0 = p.val.1 ∧ invFour x 1 = p.val.2) →
      (∀ x, P x → ∀ z : Fin 20 → 𝓞 K, (∀ j, (z j:K) = (u:K)*x j) →
        orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K (quadricDeltaStarData.eval z))) ≤ Z ∧
        ((quadricDeltaStarData.badIdeal z).val.absNorm:ℝ) ≤ L) →
      Finite (modelOrbits (rationalFour q) P) ∧ (Nat.card (modelOrbits (rationalFour q) P):ℝ) ≤
        A * L^d * Z^η)
    (Z B : ℝ) (hZ : 0 < Z) (hB : 0 < B) (t : Finset (Pair K))
    (ht : ∀ (p : Pair K) (y : Fin 20 → 𝓞 K) (hd : quadricDeltaStarData.eval y ≠ 0),
      quadricDeltaStarInvariantPair.pairOfVector y hd = twistPair (clearingFourUnit u hu ^ 2) p →
      quarticShellSlice (chosenContent c) Z (archPairOf p) →
      orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K (quadricDeltaStarData.eval y))) ≤ B*Z) :
    ∀ p ∈ t.filter (fun p => quarticShellSlice (chosenContent c) Z (archPairOf p)),
      Finite (modelOrbits (rationalFour q) (badPredicateFour q u p (Z^β))) ∧
          (Nat.card (modelOrbits (rationalFour q) (badPredicateFour q u p (Z^β))):ℝ) ≤
            A*(Z^β)^d*(B*Z)^η := by
  intro p hp
  apply hO p _ _ _ (by positivity) (by positivity)
  · exact fun x hx => ⟨hx.1,hx.2.1,hx.2.2.1⟩
  intro x hx y hy
  have hd : quadricDeltaStarData.eval y ≠ 0 := by
    have hdisc : quadricDeltaStarData.eval x = 24^12 * (shortCurve p).Δ := by
      rw [quadricDeltaStarInvariantPair.eval_formula,shortCurve_discriminant,←hx.2.1,←hx.2.2.1]
      simp only [invFour,Matrix.cons_val_zero,Matrix.cons_val_one]
      ring
    intro hn
    have h₁ := clearing_eval quadricDeltaStarData u x y hy
    rw [hn,map_zero,hdisc] at h₁
    exact mul_ne_zero (pow_ne_zero _ hu) (mul_ne_zero (by norm_num) (shortCurve p).Δ'.ne_zero) h₁.symm
  have heq := cleared_pair_four u hu x y hd hy p ⟨hx.2.1,hx.2.2.1⟩
  exact ⟨ht p y hd heq (Finset.mem_filter.mp hp).2,hx.2.2.2 y hy⟩

end SelmerRank.HigherRecord
