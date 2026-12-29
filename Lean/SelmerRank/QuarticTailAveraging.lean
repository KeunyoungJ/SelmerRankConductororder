import SelmerRank.QuarticSmallBadTail
import SelmerRank.OrbitAveraging

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField MeasureTheory MulAction
open scoped Classical NumberField ENNReal Pointwise

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem quartic_largeBadIdealBox_finite (B L : ℝ) (hB : 0≤B) :
    (quarticDeltaStarData.largeBadIdealBox (K:=K) B L).Finite := by
  apply (Set.Finite.pi' (fun _ : Fin 5=>integralArchBox_finite (K:=K) B hB)).subset
  intro x hx
  exact hx.1

section Average
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (Γ : Subgroup G) [Countable Γ]
    (μ : Measure G) [SMulInvariantMeasure G G μ]

/-- H cor:sieve-averaging for the actual integral quartic point and
orbit counting sets. The geometric inputs describe the archimedean
embedding, representatives and fundamental domain of this lattice. -/
theorem quartic_tail_average_bound (F W : Set G) (hF : IsFundamentalDomain Γ F μ)
    (hW : MeasurableSet W) (Z a b B c₁ c₂ T R : ℝ) (hR : 0≤R)
    (hfin : Finite (QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T))
    (r : QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T→X)
    (u : QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T→G)
    (φ : (Fin 5→𝓞 K)→X) (hφ : Function.Injective φ)
    (M : ℝ≥0∞)
    (hstab : ∀ q,Finite (stabilizer G (r q)) ∧ (Nat.card (stabilizer G (r q)):ℝ≥0∞)≤M)
    (S : G→Finset (Fin 5→𝓞 K))
    (hlarge : ∀ g∈F,∀ x∈S g,Z^b<((quarticDeltaStarData.badIdeal x).val.absNorm:ℝ)→
      x∈quarticDeltaStarData.largeBadIdealBox (K:=K) R (Z^b))
    (hsmall : ∀ g∈F,∀ x∈S g,((quarticDeltaStarData.badIdeal x).val.absNorm:ℝ)≤Z^b→
      ∃ hx : quarticDeltaStarData.eval x≠0,
        ∃ hs : quarticSmallBadTailCondition ⟨x,hx⟩ Z a b B c₁ c₂ T,
          let q : QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T := Quotient.mk _ ⟨⟨x,hx⟩,hs⟩
          φ x∈MulAction.orbit Γ (u q • r q) ∧ ∃ c∈W, φ x=g • (c • r q)) :
    ∫⁻ g in F,( (S g).card:ℝ≥0∞) ∂μ ≤
      ((quarticDeltaStarData.largeBadIdealBox (K:=K) R (Z^b)).ncard:ℝ≥0∞)*μ F+
        (Nat.card (QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T):ℝ≥0∞)*M*μ W⁻¹ := by
  let O := QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T
  let : Fintype O := Fintype.ofFinite _
  let N := ((quarticDeltaStarData.largeBadIdealBox (K:=K) R (Z^b)).ncard:ℝ≥0∞)
  have hpoint := quartic_largeBadIdealBox_finite (K:=K) R (Z^b) hR
  rw [Nat.card_eq_fintype_card (α:=O)]
  apply pointOrbit_integral_le Γ μ hF r u W hW (fun q=>(hstab q).1) M N
    (fun q=>(hstab q).2)
  intro g hg
  let S₁ := (S g).filter fun x=>Z^b<((quarticDeltaStarData.badIdeal x).val.absNorm:ℝ)
  let S₂ := (S g).filter fun x=>((quarticDeltaStarData.badIdeal x).val.absNorm:ℝ)≤Z^b
  have hsum : S₁.card+S₂.card=(S g).card := by
    unfold S₁ S₂
    simpa only [not_lt] using Finset.card_filter_add_card_filter_not (s:=S g)
      (p:=fun x => Z^b<((quarticDeltaStarData.badIdeal x).val.absNorm:ℝ))
  have h₁ : (S₁.card:ℝ≥0∞)≤N := by
    have he := Finset.card_le_card (show S₁⊆hpoint.toFinset from by
      intro x hx
      obtain ⟨hxm,hb⟩ := Finset.mem_filter.mp hx
      exact hpoint.mem_toFinset.mpr (hlarge g hg x hxm hb))
    rw [←Set.ncard_eq_toFinset_card _ hpoint] at he
    dsimp [N]
    exact_mod_cast he
  have h₂ : (S₂.card:ℝ≥0∞)≤∑ q : O,orbitWindowCount Γ (r q) (u q) g W := by
    have hpre (x : ↥S₂) := hsmall g hg x.val (Finset.mem_filter.mp x.property).1 (Finset.mem_filter.mp x.property).2
    choose hx hs ho using hpre
    let i (x : ↥S₂) : O := Quotient.mk _ ⟨⟨x.val,hx x⟩,hs x⟩
    exact card_le_orbitWindowCount_sum Γ S₂ r u (fun x=>φ x.val)
      (hφ.comp Subtype.val_injective) i g W (fun x=>(ho x).1) (fun x=>(ho x).2)
  rw [←hsum,Nat.cast_add]
  exact add_le_add h₁ h₂

end Average

section PowerSavingAverage
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (Γ : Subgroup G) [Countable Γ]
    (μ : Measure G) [SMulInvariantMeasure G G μ]

theorem quartic_tail_average_powerSaving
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
      (S : G→Finset (Fin 5→𝓞 K)),
      (∀ g∈F,∀ x∈S g,Z^b<((quarticDeltaStarData.badIdeal x).val.absNorm:ℝ)→
        x∈quarticDeltaStarData.largeBadIdealBox (K:=K)
          (Z^((1/6+ρ)/(Module.finrank ℚ K:ℝ))) (Z^b)) →
      (∀ g∈F,∀ x∈S g,((quarticDeltaStarData.badIdeal x).val.absNorm:ℝ)≤Z^b→
        ∃ hx : quarticDeltaStarData.eval x≠0,
          ∃ hs : quarticSmallBadTailCondition ⟨x,hx⟩ Z a b B c₁ c₂ T,
            let q : QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T := Quotient.mk _ ⟨⟨x,hx⟩,hs⟩
            φ x∈MulAction.orbit Γ (u q • r q) ∧ ∃ c∈W, φ x=g • (c • r q)) →
      ∫⁻ g in F,( (S g).card:ℝ≥0∞) ∂μ ≤
        ENNReal.ofReal (M*Z^(5/6-η))*(μ F+J*μ W⁻¹) := by
  obtain ⟨M₁,Z₁,hM₁,hZ₁,hpt⟩ := quartic_largeBadIdeal_point_bound (K:=K) b ρ hb hb' hρ hρ'
  obtain ⟨M₂,Z₂,η₂,hM₂,hZ₂,hη₂,hη₂',horb⟩ := quartic_smallBadTailOrbits_powerSaving
    hBW hA hC hS hP negative h C hf a b B c₁ c₂ ha ha' hb.le hba hsave hB hc
  let η := min (b/48) η₂
  refine ⟨max M₁ M₂,max Z₁ Z₂,η,le_trans hM₁.le (le_max_left _ _),hZ₁.trans (le_max_left _ _),
    lt_min (by positivity) hη₂,(min_le_right _ _).trans_lt hη₂',?_⟩
  intro Z hZ T hT F W hF hW r u φ hφ J hstab S hl hs
  have hz : 1≤Z := by linarith [hZ₁.trans ((le_max_left _ _).trans hZ)]
  have hp := hpt Z ((le_max_left _ _).trans hZ)
  obtain ⟨hfin,hoc⟩ := horb Z ((le_max_right _ _).trans hZ) T hT
  have h1 : ((quarticDeltaStarData.largeBadIdealBox (K:=K) (Z^((1/6+ρ)/(Module.finrank ℚ K:ℝ))) (Z^b)).ncard:ℝ)≤max M₁ M₂*Z^(5/6-η) :=
    hp.trans (mul_le_mul (le_max_left M₁ M₂)
    (Real.rpow_le_rpow_of_exponent_le hz (sub_le_sub_left (min_le_left (b/48) η₂) _))
    (by positivity) (le_trans hM₁.le (le_max_left _ _)))
  have h2 : (Nat.card (QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T):ℝ)≤max M₁ M₂*Z^(5/6-η) :=
    hoc.trans (mul_le_mul (le_max_right M₁ M₂)
    (Real.rpow_le_rpow_of_exponent_le hz (sub_le_sub_left (min_le_right (b/48) η₂) _))
    (by positivity) (le_trans hM₁.le (le_max_left _ _)))
  have hav := quartic_tail_average_bound Γ μ F W hF hW Z a b B c₁ c₂ T
    (Z^((1/6+ρ)/(Module.finrank ℚ K:ℝ))) (by positivity) hfin r u φ hφ J hstab S hl hs
  refine hav.trans ?_
  rw [mul_add,←mul_assoc]
  apply add_le_add
  · apply mul_le_mul' _ le_rfl
    exact_mod_cast (ENNReal.ofReal_le_ofReal h1)
  · apply mul_le_mul' _ le_rfl
    apply mul_le_mul' _ le_rfl
    exact_mod_cast (ENNReal.ofReal_le_ofReal h2)

end PowerSavingAverage

end SelmerRank
