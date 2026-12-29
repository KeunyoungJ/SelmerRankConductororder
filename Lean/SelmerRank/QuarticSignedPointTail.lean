import SelmerRank.RepresentationPointTail
import SelmerRank.QuarticTailAveraging

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField MeasureTheory MulAction SelmerRank.HomogeneousDiscriminant
open scoped Classical ENNReal NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Apply the actual quartic count saving to the identical signed
record weight used in the Haar estimate. The geometric premises place
the discarded points in the two counting regions. -/
theorem quartic_signedTail_average_powerSaving
    {G X : Type} [Group G] [MulAction G X] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (Γ : Subgroup G) [Countable Γ]
    (μ : Measure G) [SMulInvariantMeasure G G μ]
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K→Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (a b ρ B c₁ c₂ : ℝ)
    (ha : 0<a) (ha' : a<1/4) (hb : 0<b) (hba : b≤a/2) (hb' : b<1/18)
    (hρ : 0<ρ) (hρ' : 5*ρ<b/48)
    (hsave : b*(5+1/6)<(5/6:ℝ)*a/8) (hB : 0<B) (hc : 0<c₁) :
    ∃ M Z₀ η : ℝ,0≤M ∧ 2≤Z₀ ∧ 0<η ∧ η<5/6 ∧ ∀ Z≥Z₀, ∀ T>0,
      ∀ (F W : Set G) (_hF : IsFundamentalDomain Γ F μ) (_hW : MeasurableSet W)
      (r : QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T→X)
      (u : QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T→G)
      (φ : (Fin 5→𝓞 K)→X) (_hφ : Function.Injective φ)
      (J : ℝ≥0∞)
      (_hstab : ∀ q,Finite (stabilizer G (r q)) ∧ (Nat.card (stabilizer G (r q)):ℝ≥0∞)≤J)
      (S : G→Finset (Fin 5→𝓞 K))
      (w : AdelicVectors K 5→FinitePrime K→ℝ)
      (Ψ : AdelicVectors K 5→Finset (FinitePrime K)→ℝ),
      (∀ x v,|w x v|≤1) → (∀ x J,|Ψ x J|≤1) →
      (∀ g∈F,∀ x∈S g,quarticDeltaStarData.eval x≠0 ∧
        orderProduct (fun v=>coeffOrder v (algebraMap (𝓞 K) K (quarticDeltaStarData.eval x)))≤B*Z) →
      (∀ g∈F,∀ x∈S g,Z^a<((quarticDeltaStarData.squareDiscIdeal x).absNorm:ℝ) →
        Z^b<((quarticDeltaStarData.badIdeal x).val.absNorm:ℝ)→
        x∈quarticDeltaStarData.largeBadIdealBox (K:=K)
          (Z^((1/6+ρ)/(Module.finrank ℚ K:ℝ))) (Z^b)) →
      (∀ g∈F,∀ x∈S g,Z^a<((quarticDeltaStarData.squareDiscIdeal x).absNorm:ℝ) →
        ((quarticDeltaStarData.badIdeal x).val.absNorm:ℝ)≤Z^b→
        ∃ hx : quarticDeltaStarData.eval x≠0,
          ∃ hs : quarticSmallBadTailCondition ⟨x,hx⟩ Z a b B c₁ c₂ T,
            let q : QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T := Quotient.mk _ ⟨⟨x,hx⟩,hs⟩
            φ x∈MulAction.orbit Γ (u q • r q) ∧ ∃ c∈W, φ x=g • (c • r q)) →
      ∫⁻ g in F,∑ x∈S g,quarticDeltaStarData.weightError (quarticDeltaStarData.exceptionalPlaces K) (Z^a)
        (HomogeneousDiscriminant.signedRecordWeight (quarticDeltaStarData.exceptionalPlaces K) w Ψ)
        (HomogeneousDiscriminant.diagonalVector x) ∂μ ≤
        ENNReal.ofReal (M*Z^(5/6-η))*(μ F+J*μ W⁻¹) := by
  obtain ⟨M,Z₀,η,hM,hZ₀,hη,hη',hcount⟩ := quartic_tail_average_powerSaving (X:=X) Γ μ hBW hA hC hS hP
    negative h C hf a b ρ B c₁ c₂ ha ha' hb hba hb' hρ hρ' hsave hB hc
  let D := quarticDeltaStarData
  let Sfixed := D.exceptionalPlaces K
  obtain ⟨C₀,hC₀,hcost⟩ := D.diagonalVector_weightError Sfixed (η/2) (by positivity : 0<η/2)
  refine ⟨C₀*B^(η/2)*M,Z₀,η/2,by positivity,hZ₀,by positivity,by linarith,?_⟩
  intro Z hZ T hT F W hF hW r u φ hφ J hstab S w Ψ hw hΨ hpoint hl hs
  let S₀ := fun g=>(S g).filter (fun x=>Z^a<((D.squareDiscIdeal x).absNorm:ℝ))
  let E := fun x=>D.weightError Sfixed (Z^a) (HomogeneousDiscriminant.signedRecordWeight Sfixed w Ψ)
    (HomogeneousDiscriminant.diagonalVector x)
  have hZpos : 0<Z := by linarith [hZ₀.trans hZ]
  have he (g : G) (hg : g∈F) : (∑ x∈S g,E x)=∑ x∈S₀ g,E x := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hnot
    have hsmall : ((D.squareDiscIdeal x).absNorm:ℝ)≤Z^a := le_of_not_gt fun hgt=>
      hnot (Finset.mem_filter.mpr ⟨hx,hgt⟩)
    apply D.weightError_of_small
    rw [D.diagonalVector_full_selectedIdeal x (hpoint g hg x hx).1]
    exact hsmall
  have hbnd := hcount Z hZ T hT F W hF hW r u φ hφ J hstab S₀
    (fun g hg x hx hx' => hl g hg x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2 hx')
    (fun g hg x hx hx' => hs g hg x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2 hx')
  have hweight := weightedTail_lintegral_bound_null μ F S₀ (fun _=>E) Z M (C₀*B^(η/2)) η (η/2)
    hZpos hM (by positivity) (μ F+J*μ W⁻¹) hbnd (fun g hg x hx=>by
      have hxp := hpoint g hg x (Finset.mem_filter.mp hx).1
      have hh := hcost x hxp.1 (B*Z) (Z^a) hxp.2 w Ψ hw hΨ
      rw [Real.mul_rpow hB.le hZpos.le,←mul_assoc] at hh
      exact hh) hF.nullMeasurableSet
  have hini : (∫⁻ g in F,∑ x∈S g,E x ∂μ) = ∫⁻ g in F,∑ x∈S₀ g,E x ∂μ :=
    lintegral_congr_ae (by filter_upwards [ae_restrict_mem₀ hF.nullMeasurableSet] with g hg using he g hg)
  change (∫⁻ g in F,∑ x∈S g,E x ∂μ)≤_
  rw [hini]
  rw [show (5/6:ℝ)-η+η/2=5/6-η/2 by ring] at hweight
  exact hweight

end SelmerRank
