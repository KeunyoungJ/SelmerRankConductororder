import SelmerRank.DiscriminantIdealResidues
import SelmerRank.IdealDivisorCutoff

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField Set
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem finite_nonzeroIdeal_norm_le (X : ℝ) : {I : NonzeroIntegralIdeal K | (I.val.absNorm:ℝ)≤X}.Finite := by
  obtain ⟨m,hm⟩ := exists_nat_gt X
  apply ((Ideal.finite_setOfPred_absNorm_le (S:=𝓞 K) m).preimage Subtype.val_injective.injOn).subset
  intro I hI
  change I.val.absNorm≤m
  exact_mod_cast (show (I.val.absNorm:ℝ)≤m from hI.trans hm.le)

def idealNormInterval (L X : ℝ) : Finset (NonzeroIntegralIdeal K) :=
  ((finite_nonzeroIdeal_norm_le (K:=K) X).toFinset).filter fun I=>L<(I.val.absNorm:ℝ)

theorem mem_idealNormInterval (L X : ℝ) (I : NonzeroIntegralIdeal K) :
    I∈idealNormInterval (K:=K) L X ↔ L<(I.val.absNorm:ℝ) ∧ (I.val.absNorm:ℝ)≤X := by
  simp [idealNormInterval,and_comm]

namespace HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)

def smallIdealBadBox (B L : ℝ) (hB : 0≤B) : Finset (Fin (n+1)→𝓞 K) :=
  (idealNormInterval (K:=K) L (L^2)).biUnion fun I=>D.integralBadBox I B hB

theorem mem_smallIdealBadBox (B L : ℝ) (hB : 0≤B) (x : Fin (n+1)→𝓞 K) :
    x∈D.smallIdealBadBox B L hB ↔
      ∃ I : NonzeroIntegralIdeal K,L<(I.val.absNorm:ℝ) ∧ (I.val.absNorm:ℝ)≤L^2 ∧
        x∈D.integralBadBox I B hB := by
  simp [smallIdealBadBox,mem_idealNormInterval,and_assoc]

theorem badIdealMass_interval_bound (hn : 0<n) (he : 0<e) (L : ℝ) (hL : 0<L) :
    ∑ I∈idealNormInterval (K:=K) L (L^2),representationIdealMass D.badMass I ≤
      (∑' I : NonzeroIntegralIdeal K,(I.val.absNorm:ℝ)^(1/(4*e):ℝ)*representationIdealMass D.badMass I)/
        L^(1/(4*e):ℝ) := by
  let τ : ℝ := 1/(4*e)
  let f := fun I : NonzeroIntegralIdeal K=>(I.val.absNorm:ℝ)^τ*representationIdealMass D.badMass I
  let R := idealNormInterval (K:=K) L (L^2)
  have hτ : 0≤τ := by dsimp [τ]; positivity
  have hf : ∀ I,0≤f I := fun I=>mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Finset.prod_nonneg fun v _=>D.badMass_nonneg v _)
  have hs : Summable f := D.badIdealSeries_summable hn he
  have hLτ : 0<L^τ := Real.rpow_pos_of_pos hL _
  apply (le_div_iff₀ hLτ).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ I∈R,f I := by
      apply Finset.sum_le_sum
      intro I hI
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hL.le
        ((mem_idealNormInterval L (L^2) I).mp hI).1.le hτ)
        (Finset.prod_nonneg fun v _=>D.badMass_nonneg v _)
    _ ≤ _ := hs.sum_le_tsum R (fun I _=>hf I)

theorem smallIdealBadBox_bound (hn : 0<n) (he : 0<e) :
    ∃ C : ℝ,0<C ∧ ∀ B L : ℝ,∀ hB : 0≤B,0<L→L^2≤B^(Module.finrank ℚ K)→
      ((D.smallIdealBadBox (K:=K) B L hB).card:ℝ)≤
        C*B^(Module.finrank ℚ K*(n+1))/L^(1/(4*e):ℝ) := by
  let τ : ℝ := 1/(4*e)
  let s := ∑' I : NonzeroIntegralIdeal K,(I.val.absNorm:ℝ)^τ*representationIdealMass D.badMass I
  let c : ℝ := (2*3^(Module.finrank ℚ K))^(n+1)
  have hs : 0≤s := tsum_nonneg fun I=>mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Finset.prod_nonneg fun v _=>D.badMass_nonneg v _)
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨c*(1+s),by positivity,?_⟩
  intro B L hB hL hBL
  let R := idealNormInterval (K:=K) L (L^2)
  have hcount : ((D.smallIdealBadBox (K:=K) B L hB).card:ℝ)≤
      ∑ I∈R,((D.integralBadBox I B hB).card:ℝ) := by
    exact_mod_cast Finset.card_biUnion_le (s:=R) (t:=fun I=>D.integralBadBox I B hB)
  calc
    _ ≤ _ := hcount
    _ ≤ ∑ I∈R,c*B^(Module.finrank ℚ K*(n+1))*representationIdealMass D.badMass I := by
      apply Finset.sum_le_sum
      intro I hI
      exact D.integralBadBox_card I B hB (((mem_idealNormInterval L (L^2) I).mp hI).2.trans hBL)
    _ = c*B^(Module.finrank ℚ K*(n+1))*(∑ I∈R,representationIdealMass D.badMass I) := by rw [Finset.mul_sum]
    _ ≤ c*B^(Module.finrank ℚ K*(n+1))*(s/L^τ) :=
      mul_le_mul_of_nonneg_left (D.badIdealMass_interval_bound (K:=K) hn he L hL) (by positivity)
    _ ≤ _ := by
      calc
        _ ≤ c*B^(Module.finrank ℚ K*(n+1))*((1+s)/L^τ) := by gcongr; linarith
        _ = _ := by ring

end HomogeneousDiscriminant
end SelmerRank
