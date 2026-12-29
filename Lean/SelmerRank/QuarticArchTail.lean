import SelmerRank.QuarticArchAction
import SelmerRank.QuarticTailAveraging

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Specialization of the orbit averaging argument to the actual
archimedean projective quartic representation and arithmetic group.
The remaining geometric inputs are the fundamental domain, its
measure, chosen section and window containment. -/
theorem quarticArchTail_average_bound
    [MeasurableSpace (QuarticArchGroup K)] [MeasurableMul₂ (QuarticArchGroup K)]
    [MeasurableInv (QuarticArchGroup K)] (μ : Measure (QuarticArchGroup K))
    [SMulInvariantMeasure (QuarticArchGroup K) (QuarticArchGroup K) μ]
    (F W : Set (QuarticArchGroup K))
    (hF : IsFundamentalDomain (quarticArchArithmeticGroup K) F μ) (hW : MeasurableSet W)
    (Z a b B c₁ c₂ T R : ℝ) (hR : 0≤R)
    (hfin : Finite (QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T))
    (r : QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T→QuarticArchSpace K)
    (hr : ∀ q v,(r q v).nonsingular)
    (u : QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T→QuarticArchGroup K)
    (hrep : ∀ q,quarticArchEmbedding (integralQuartic q.out.val.val)=u q • r q)
    (S : QuarticArchGroup K→Finset (Fin 5→𝓞 K))
    (hlarge : ∀ g∈F,∀ x∈S g,Z^b<((quarticDeltaStarData.badIdeal x).val.absNorm:ℝ)→
      x∈quarticDeltaStarData.largeBadIdealBox (K:=K) R (Z^b))
    (hsmall : ∀ g∈F,∀ x∈S g,((quarticDeltaStarData.badIdeal x).val.absNorm:ℝ)≤Z^b→
      ∃ hx : quarticDeltaStarData.eval x≠0,
        ∃ hs : quarticSmallBadTailCondition ⟨x,hx⟩ Z a b B c₁ c₂ T,
          let q : QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T := Quotient.mk _ ⟨⟨x,hx⟩,hs⟩
          ∃ c∈W,quarticArchEmbedding (integralQuartic x)=g • (c • r q)) :
    ∫⁻ g in F,((S g).card:ℝ≥0∞) ∂μ ≤
      ((quarticDeltaStarData.largeBadIdealBox (K:=K) R (Z^b)).ncard:ℝ≥0∞)*μ F+
        (Nat.card (QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T):ℝ≥0∞)*
          (24:ℝ≥0∞)^(Fintype.card (InfinitePlace K))*μ W⁻¹ := by
  let : Countable (quarticArchArithmeticGroup K) := quarticArchArithmetic_countable
  refine quartic_tail_average_bound (quarticArchArithmeticGroup K) μ F W hF hW Z a b B c₁ c₂ T R hR hfin
    r u (quarticArchEmbedding ∘ integralQuartic)
    (quarticArchEmbedding_injective.comp integralQuartic_injective) _ (fun q=>?_) S hlarge ?_
  · obtain ⟨hf,hc⟩ := quarticArchStabilizer_bound (r q) (hr q)
    exact ⟨hf,by exact_mod_cast hc⟩
  · intro g hg x hx hb
    obtain ⟨hn,hs,hw⟩ := hsmall g hg x hx hb
    let q : QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T := Quotient.mk _ ⟨⟨x,hn⟩,hs⟩
    refine ⟨hn,hs,?_ ,hw⟩
    change quarticArchEmbedding (integralQuartic x)∈
      MulAction.orbit (quarticArchArithmeticGroup K) (u q • r q)
    rw [←hrep q,quarticArchArithmetic_orbit_iff]
    have he := Quotient.out_eq q
    exact Quotient.exact he.symm


/-- The two tail estimates for the actual quartic archimedean group.
The geometric measure and section conditions match the bounded
windows used in the averaging argument. -/
theorem quarticArchTail_average_powerSaving
    [MeasurableSpace (QuarticArchGroup K)] [MeasurableMul₂ (QuarticArchGroup K)]
    [MeasurableInv (QuarticArchGroup K)] (μ : Measure (QuarticArchGroup K))
    [SMulInvariantMeasure (QuarticArchGroup K) (QuarticArchGroup K) μ]
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K→Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (a b ρ B c₁ c₂ : ℝ)
    (ha : 0<a) (ha' : a<1/4) (hb : 0<b) (hba : b≤a/2) (hb' : b<1/18)
    (hρ : 0<ρ) (hρ' : 5*ρ<b/48)
    (hsave : b*(5+1/6)<(5/6:ℝ)*a/8) (hB : 0<B) (hc : 0<c₁) :
    ∃ M Z₀ η : ℝ,0≤M ∧ 2≤Z₀ ∧ 0<η ∧ η<5/6 ∧ ∀ Z≥Z₀,∀ T>0,
      ∀ (F W : Set (QuarticArchGroup K)) (_hF : IsFundamentalDomain (quarticArchArithmeticGroup K) F μ)
        (_hW : MeasurableSet W)
        (r : QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T→QuarticArchSpace K)
        (_hr : ∀ q v,(r q v).nonsingular)
        (u : QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T→QuarticArchGroup K)
        (_hrep : ∀ q,quarticArchEmbedding (integralQuartic q.out.val.val)=u q • r q)
        (S : QuarticArchGroup K→Finset (Fin 5→𝓞 K)),
      (∀ g∈F,∀ x∈S g,Z^b<((quarticDeltaStarData.badIdeal x).val.absNorm:ℝ)→
        x∈quarticDeltaStarData.largeBadIdealBox (K:=K)
          (Z^((1/6+ρ)/(Module.finrank ℚ K:ℝ))) (Z^b)) →
      (∀ g∈F,∀ x∈S g,((quarticDeltaStarData.badIdeal x).val.absNorm:ℝ)≤Z^b→
        ∃ hx : quarticDeltaStarData.eval x≠0,
          ∃ hs : quarticSmallBadTailCondition ⟨x,hx⟩ Z a b B c₁ c₂ T,
            let q : QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T := Quotient.mk _ ⟨⟨x,hx⟩,hs⟩
            ∃ c∈W,quarticArchEmbedding (integralQuartic x)=g • (c • r q)) →
      ∫⁻ g in F,((S g).card:ℝ≥0∞) ∂μ ≤
        ENNReal.ofReal (M*Z^(5/6-η))*(μ F+(24:ℝ≥0∞)^(Fintype.card (InfinitePlace K))*μ W⁻¹) := by
  let : Countable (quarticArchArithmeticGroup K) := quarticArchArithmetic_countable
  obtain ⟨M,Z₀,η,hM,hZ,hη,hη',hcnt⟩ :=
    quartic_tail_average_powerSaving (X:=QuarticArchSpace K) (quarticArchArithmeticGroup K) μ
      hBW hA hC hS hP negative h C hf a b ρ B c₁ c₂ ha ha' hb hba hb' hρ hρ' hsave hB hc
  refine ⟨M,Z₀,η,hM,hZ,hη,hη',?_⟩
  intro Z hz T ht F W hF hW r hr u hrep S hl hs
  refine hcnt Z hz T ht F W hF hW r u (quarticArchEmbedding ∘ integralQuartic)
    (quarticArchEmbedding_injective.comp integralQuartic_injective)
    ((24:ℝ≥0∞)^(Fintype.card (InfinitePlace K))) ?_ S hl ?_
  · intro q
    obtain ⟨hf,hc⟩ := quarticArchStabilizer_bound (r q) (hr q)
    exact ⟨hf,by exact_mod_cast hc⟩
  · intro g hg x hx hb'
    obtain ⟨hn,hcond,hw⟩ := hs g hg x hx hb'
    let q : QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T := Quotient.mk _ ⟨⟨x,hn⟩,hcond⟩
    refine ⟨hn,hcond,?_,hw⟩
    change quarticArchEmbedding (integralQuartic x)∈
      MulAction.orbit (quarticArchArithmeticGroup K) (u q • r q)
    rw [←hrep q,quarticArchArithmetic_orbit_iff]
    exact Quotient.exact (Quotient.out_eq q).symm

end SelmerRank
