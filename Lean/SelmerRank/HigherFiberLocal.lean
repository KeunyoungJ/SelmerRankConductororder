import SelmerRank.HigherFiberClearing

/-! Solubility away from the cleared discriminant for rational points
integral on a fixed beta lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HigherLocalModels HomogeneousDiscriminant WeilPairAdmissible

variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e)

theorem outside_cleared (u : 𝓞 K) (hu : (u:K) ≠ 0)
    (y : Fin (n+1) → K) (hy : D.eval y ≠ 0) (z : Fin (n+1) → 𝓞 K)
    (hz : ∀ i, (z i:K) = (u:K)*y i) (v : FinitePrime K)
    (hv : v ∉ coeffSupport (algebraMap (𝓞 K) K (D.eval z)))
    (a : Fin (n+1) → LocalIntegers v)
    (h : ((D.eval a : LocalIntegers v) : LocalField v) = algebraMap K (LocalField v) (D.eval y)) :
    D.eval a ≠ 0 ∧ localNatOrder v (D.eval a) = 0 := by
  have hn : D.eval a ≠ 0 := by
    intro he
    rw [he,ZeroMemClass.coe_zero] at h
    exact (map_ne_zero _).mpr hy h.symm
  have he := localNatOrder_val v _ hn
  rw [h,localValuation_algebraMap_exp v hy,residueThreshold,WithZero.exp_injective.eq_iff] at he
  have ho := not_not.mp (fun h => hv ((mem_coeffSupport _ _).mpr h))
  rw [clearing_eval D u y z hz,coeffOrder_mul v (pow_ne_zero _ hu) hy,coeffOrder_pow v hu] at ho
  have h₀ : 0 ≤ (e:ℤ)*coeffOrder v (u:K) := mul_nonneg (Nat.cast_nonneg (α:=ℤ) e) (globalInteger_coeffOrder_nonneg v u)
  exact ⟨hn,by omega⟩

theorem outside_extra (u : 𝓞 K) (hu : (u:K) ≠ 0) (he : 0 < e)
    (y : Fin (n+1) → K) (hy : D.eval y ≠ 0) (z : Fin (n+1) → 𝓞 K)
    (hz : ∀ i, (z i:K) = (u:K)*y i) (v : FinitePrime K)
    (hv : v ∉ coeffSupport (algebraMap (𝓞 K) K (D.eval z)))
    (ho : 0 ≤ coeffOrder v (D.eval y)) : coeffOrder v (u:K) = 0 := by
  have h := not_not.mp (fun h => hv ((mem_coeffSupport _ _).mpr h))
  rw [clearing_eval D u y z hz,coeffOrder_mul v (pow_ne_zero _ hu) hy,coeffOrder_pow v hu] at h
  have h₀ := globalInteger_coeffOrder_nonneg v u
  have h₁ : 0 ≤ coeffOrder v (u:K) := h₀
  have h₂ := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ e by omega) h₁
  omega


section Four
open QuadricWeilGroup QuadricAdelicAction QuadricWeilBeta
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
local instance outsideCharFour (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem outside_four (hL : LowFour K) (q : QuadricWeilBeta.Class K)
    (p : Pair K) (y : Fin 20 → K)
    (hp : invFour y 0 = p.val.1 ∧ invFour y 1 = p.val.2)
    (hi : integralFour q y) (u : 𝓞 K) (hu : (u:K) ≠ 0)
    (z : Fin 20 → 𝓞 K) (hz : ∀ i, (z i:K) = (u:K)*y i)
    (v : FinitePrime K) (hv : v ∉ coeffSupport (algebraMap (𝓞 K) K (quadricDeltaStarData.eval z)))
    (hw : v ∉ wildPlaces K) :
    solubleFour (model y v) := by
  have hd : quadricDeltaStarData.eval y = 24^12 * (shortCurve p).Δ := by
    rw [quadricDeltaStarInvariantPair.eval_formula,shortCurve_discriminant,←hp.1,←hp.2]
    simp only [invFour,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  have hne : quadricDeltaStarData.eval y ≠ 0 := hd.trans_ne (mul_ne_zero (by norm_num) (shortCurve p).Δ'.ne_zero)
  let a : Fin 20 → LocalIntegers v := fun i => ⟨_,hi v i⟩
  have ha : (LocalIntegers v).subtype ∘ a = beta q v • model y v := rfl
  have he := record_four p y hp v _ a ha
  rw [←hd] at he
  obtain ⟨hn,ho⟩ := outside_cleared quadricDeltaStarData u hu y hne z hz v hv a he
  rw [quadricDeltaStarData_eval] at hn ho
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
  rw [localNatOrder_mul_of_ne_zero v _ _ h₁ h₂] at ho
  have hs := (hL v hw a h₂ (by omega)).1
  rw [ha] at hs
  have e := quadric_invariant (beta q v)⁻¹ _ hs
  change solubleFour ((beta q v)⁻¹ • (beta q v • model y v)) at e
  rw [inv_smul_smul] at e
  exact e

end Four

section Five
open PfaffianWeilGroup PfaffianAdelicAction PfaffianWeilBeta
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
local instance outsideCharFive (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem outside_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (hL : LowFive K) (q : PfaffianWeilBeta.Class K)
    (p : Pair K) (y : Fin 50 → K)
    (hp : invFive hD N₀ y 0 = p.val.1 ∧ invFive hD N₀ y 1 = p.val.2)
    (hi : integralFive q y) (u : 𝓞 K) (hu : (u:K) ≠ 0)
    (z : Fin 50 → 𝓞 K) (hz : ∀ i, (z i:K) = (u:K)*y i)
    (v : FinitePrime K) (hv : v ∉ coeffSupport (algebraMap (𝓞 K) K ((pfaffianScaledDiscriminantData hD).eval z)))
    (hw : v ∉ wildPlaces K) :
    solubleFive (model y v) := by
  have hd : (pfaffianScaledDiscriminantData hD).eval y = 6^12 * (shortCurve p).Δ := by
    rw [(pfaffianActualInvariantPair hD N₀).eval_formula,shortCurve_discriminant,←hp.1,←hp.2]
    simp only [invFive,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  have hne : (pfaffianScaledDiscriminantData hD).eval y ≠ 0 := hd.trans_ne (mul_ne_zero (by norm_num) (shortCurve p).Δ'.ne_zero)
  let a : Fin 50 → LocalIntegers v := fun i => ⟨_,hi v i⟩
  have ha : (LocalIntegers v).subtype ∘ a = beta q v • model y v := rfl
  have he := record_five hInv hD N₀ p y hp v _ a ha
  rw [←hd] at he
  obtain ⟨hn,ho⟩ := outside_cleared (pfaffianScaledDiscriminantData hD) u hu y hne z hz v hv a he
  rw [pfaffianScaledDiscriminantData_eval] at hn ho
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
  rw [localNatOrder_mul_of_ne_zero v _ _ h₁ h₂] at ho
  have hs := (hL v hw a h₂ (by omega)).1
  rw [ha] at hs
  have e := pfaffian_invariant (beta q v)⁻¹ _ hs
  change solubleFive ((beta q v)⁻¹ • (beta q v • model y v)) at e
  rw [inv_smul_smul] at e
  exact e

end Five


section FourCount
open QuadricWeilGroup QuadricAdelicAction QuadricWeilBeta
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
variable (hR : ReductionLawInput K) (hI : LocalInertiaCriterion K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)

include hR hI hf in
theorem cleared_rational_four (hL : LowFour K)
    (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : QuadricWeilBeta.Class K) (u : 𝓞 K) (hu : (u:K) ≠ 0)
      (p : Pair K) (Z : ℝ),
      let r := twistPair (clearingFourUnit u hu ^ 2) p
      let S := coeffSupport (shortCurve r).Δ
      primeSetNorm S ≤ Z → wildPlaces K ⊆ S →
      (∀ v ∉ S, (4:𝓞 K) ∉ v.asIdeal) →
      ∀ {X : Type} (y : X → Fin 20 → K),
        (∀ i j, y j ∈ MulAction.orbit (GroupFour K) (y i) → i = j) →
        (∀ i, invFour (y i) 0 = p.val.1 ∧ invFour (y i) 1 = p.val.2) →
        (∀ i, integralFour q (y i)) →
        (∀ i, ∃ z : Fin 20 → 𝓞 K, ∀ j, (z j:K) = (u:K)*y i j) →
        Finite X ∧ (Nat.card X:ℝ) ≤ A*Z^ε := by
  obtain ⟨A,hA,h⟩ := rational_count_four hR hI C hf  ε he
  refine ⟨A,hA,fun q u hu p Z => ?_⟩
  intro r S hZ hw hm X y hi hp hy hz
  by_cases hX : Nonempty X
  · choose z hz' using hz
    have hd (i) : quadricDeltaStarData.eval (z i) ≠ 0 := by
      have hd : quadricDeltaStarData.eval (y i) = 24^12 * (shortCurve p).Δ := by
        rw [quadricDeltaStarInvariantPair.eval_formula,shortCurve_discriminant,←(hp i).1,←(hp i).2]
        simp only [invFour,Matrix.cons_val_zero,Matrix.cons_val_one]
        ring
      intro h₀
      have h₁ := clearing_eval quadricDeltaStarData u (y i) (z i) (hz' i)
      rw [h₀,map_zero,hd] at h₁
      exact mul_ne_zero (pow_ne_zero _ hu) (mul_ne_zero (by norm_num) (shortCurve p).Δ'.ne_zero) h₁.symm
    have ht (i) := cleared_pair_four u hu (y i) (z i) (hd i) (hz' i) p (hp i)
    have hs (i) : coeffSupport (algebraMap (𝓞 K) K (quadricDeltaStarData.eval (z i))) = S := by
      rw [←quadricDeltaStarInvariantPair.pairOfVector_discriminant (z i) (hd i),ht i]
    refine h p S Z hZ (fun v hv => ⟨hm v hv,?_⟩) y hi hp (fun i v hv => ?_)
    · exact cleared_good_twist quadricDeltaStarInvariantPair (z hX.some) (hd _) p _ (ht _) v
        (by rw [hs]; exact hv)
    · exact outside_four hL q p (y i) (hp i) (hy i) u hu (z i) (hz' i) v
        (by rw [hs]; exact hv) (fun e => hv (hw e))
  · let : IsEmpty X := not_nonempty_iff.mp hX
    have hZ' := (primeSetNorm_pos S).le.trans hZ
    refine ⟨inferInstance,?_⟩
    rw [show Nat.card X = 0 by simp,Nat.cast_zero]
    positivity

end FourCount

section FiveCount
open PfaffianWeilGroup PfaffianAdelicAction PfaffianWeilBeta
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
variable (hR : ReductionLawInput K) (hI : LocalInertiaCriterion K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)

include hR hI hf in
theorem cleared_rational_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit) (hL : LowFive K)
    (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : PfaffianWeilBeta.Class K) (u : 𝓞 K) (hu : (u:K) ≠ 0)
      (p : Pair K) (Z : ℝ),
      let r := twistPair (clearingFiveUnit u hu ^ 2) p
      let S := coeffSupport (shortCurve r).Δ
      primeSetNorm S ≤ Z → wildPlaces K ⊆ S →
      (∀ v ∉ S, (5:𝓞 K) ∉ v.asIdeal) →
      ∀ {X : Type} (y : X → Fin 50 → K),
        (∀ i j, y j ∈ MulAction.orbit (GroupFive K) (y i) → i = j) →
        (∀ i, invFive hD N₀ (y i) 0 = p.val.1 ∧ invFive hD N₀ (y i) 1 = p.val.2) →
        (∀ i, integralFive q (y i)) →
        (∀ i, ∃ z : Fin 50 → 𝓞 K, ∀ j, (z j:K) = (u:K)*y i j) →
        Finite X ∧ (Nat.card X:ℝ) ≤ A*Z^ε := by
  obtain ⟨A,hA,h⟩ := rational_count_five hR hI C hf hInv hD N₀ hB ε he
  refine ⟨A,hA,fun q u hu p Z => ?_⟩
  intro r S hZ hw hm X y hi hp hy hz
  by_cases hX : Nonempty X
  · choose z hz' using hz
    have hd (i) : (pfaffianScaledDiscriminantData hD).eval (z i) ≠ 0 := by
      have hd : (pfaffianScaledDiscriminantData hD).eval (y i) = 6^12 * (shortCurve p).Δ := by
        rw [(pfaffianActualInvariantPair hD N₀).eval_formula,shortCurve_discriminant,←(hp i).1,←(hp i).2]
        simp only [invFive,Matrix.cons_val_zero,Matrix.cons_val_one]
        ring
      intro h₀
      have h₁ := clearing_eval (pfaffianScaledDiscriminantData hD) u (y i) (z i) (hz' i)
      rw [h₀,map_zero,hd] at h₁
      exact mul_ne_zero (pow_ne_zero _ hu) (mul_ne_zero (by norm_num) (shortCurve p).Δ'.ne_zero) h₁.symm
    have ht (i) := cleared_pair_five hD N₀ u hu (y i) (z i) (hd i) (hz' i) p (hp i)
    have hs (i) : coeffSupport (algebraMap (𝓞 K) K ((pfaffianScaledDiscriminantData hD).eval (z i))) = S := by
      rw [←(pfaffianActualInvariantPair hD N₀).pairOfVector_discriminant (z i) (hd i),ht i]
    refine h p S Z hZ (fun v hv => ⟨hm v hv,?_⟩) y hi hp (fun i v hv => ?_)
    · exact cleared_good_twist (pfaffianActualInvariantPair hD N₀) (z hX.some) (hd _) p _ (ht _) v
        (by rw [hs]; exact hv)
    · exact outside_five hInv hD N₀ hL q p (y i) (hp i) (hy i) u hu (z i) (hz' i) v
        (by rw [hs]; exact hv) (fun e => hv (hw e))
  · let : IsEmpty X := not_nonempty_iff.mp hX
    have hZ' := (primeSetNorm_pos S).le.trans hZ
    refine ⟨inferInstance,?_⟩
    rw [show Nat.card X = 0 by simp,Nat.cast_zero]
    positivity

end FiveCount

end SelmerRank.HigherRecord
