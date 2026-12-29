import SelmerRank.InvariantPairSmallBad
import SelmerRank.IntegralIdealNormCount
import SelmerRank.IntegralBoxPacking

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField NumberField.mixedEmbedding Filter Asymptotics
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Height bounds at every infinite place, using the same unweighted
archimedean height as the annulus used in the small bad-ideal estimate. -/
def BalancedPair (E : IsoClass K) (I : NonzeroIntegralIdeal K) (c₁ c₂ T : ℝ) :=
  {p : Pair K // pairClass p=E ∧ contentIdeal p=(I.val:NFFractionalIdeal K) ∧
    ∀ v : InfinitePlace K, c₁*T≤archLocalHeight p v ∧ archLocalHeight p v≤c₂*T}

omit [NumberField K] in
theorem unitScale_archLocalHeight (u : (𝓞 K)ˣ) (p : Pair K) (v : InfinitePlace K) :
    archLocalHeight (unitScale u p) v=(v (u:K))^12*archLocalHeight p v :=
  archLocalHeight_twistSq p _ v

theorem boundedUnit_between_balanced {E : IsoClass K} {I : NonzeroIntegralIdeal K}
    {c₁ c₂ T : ℝ} (h₁ : 0<c₁) (hT : 0<T)
    (p q : BalancedPair E I c₁ c₂ T) :
    ∃ u : (𝓞 K)ˣ, q.val=unitScale u p.val ∧
      (u.val:𝓞 K)∈integralArchBox (max 1 (c₂/c₁)) := by
  have hscale : (scale K 2).r p.val q.val :=
    Quotient.exact (p.property.1.trans q.property.1.symm)
  obtain ⟨u,hu⟩ := unit_of_same_content p.val q.val hscale
    (p.property.2.1.trans q.property.2.1.symm)
  refine ⟨u,hu,?_⟩
  change ‖mixedEmbedding K (algebraMap (𝓞 K) K u.val)‖≤max 1 (c₂/c₁)
  rw [norm_eq_sup'_normAtPlace]
  apply Finset.sup'_le
  intro v _
  rw [normAtPlace_apply]
  have hq := (q.property.2.2 v).2
  have hp := (p.property.2.2 v).1
  change q.val=unitScale u p.val at hu
  rw [hu,unitScale_archLocalHeight] at hq
  have hpos : 0<v (u:K) := Units.pos_at_place u v
  have h := (mul_le_mul_of_nonneg_left hp (by positivity : 0≤(v (u:K))^12)).trans hq
  have hu12 : (v (u:K))^12≤c₂/c₁ := by
    apply (le_div_iff₀ h₁).mpr
    apply (le_of_mul_le_mul_right _ hT)
    linarith only [h,show (v (u:K))^12*c₁*T=(v (u:K))^12*(c₁*T) by ring]
  by_contra! hn
  have hv : 1≤v (u:K) := (le_max_left _ _).trans hn.le
  have hv12 : v (u:K)≤(v (u:K))^12 := by
    have h := pow_le_pow_right₀ hv (show 1≤(12:ℕ) by decide)
    simpa only [pow_one] using h
  exact not_lt_of_ge (le_max_right _ _) (hn.trans_le (hv12.trans hu12))

theorem balancedPair_card_bound (c₁ c₂ : ℝ) (h₁ : 0<c₁) :
    ∃ C : ℝ, 0≤C ∧ ∀ (E : IsoClass K) (I : NonzeroIntegralIdeal K) (T : ℝ),
      0<T→Finite (BalancedPair E I c₁ c₂ T) ∧
        (Nat.card (BalancedPair E I c₁ c₂ T):ℝ)≤C := by
  let B := max 1 (c₂/c₁)
  let U := integralArchBoxFinset (K:=K) B (zero_le_one.trans (le_max_left _ _))
  refine ⟨U.card,by positivity,?_⟩
  intro E I T hT
  by_cases he : Nonempty (BalancedPair E I c₁ c₂ T)
  · obtain ⟨p⟩ := he
    choose u hu hmem using boundedUnit_between_balanced h₁ hT p
    let f (q : BalancedPair E I c₁ c₂ T) : ↥U :=
      ⟨(u q).val,(integralArchBoxFinset_mem B (zero_le_one.trans (le_max_left _ _)) _).mpr (hmem q)⟩
    have hinj : Function.Injective f := by
      intro q q' h
      have hunit : u q=u q' := Units.ext (congrArg Subtype.val h)
      apply Subtype.ext
      rw [hu q,hu q',hunit]
    refine ⟨Finite.of_injective f hinj,?_⟩
    have h := Nat.card_le_card_of_injective f hinj
    rw [Nat.card_eq_fintype_card (α:=↥U),Fintype.card_coe] at h
    exact_mod_cast h
  · let : IsEmpty (BalancedPair E I c₁ c₂ T) := not_nonempty_iff.mp he
    refine ⟨inferInstance,?_⟩
    simp

/-- The finite set of pairs, before the fixed-invariant orbit count,
has conductor and content norm budgets and one annulus. -/
abbrev BoundedInvariantPair (hC : LocalConductorInput K) (Y L c₁ c₂ T : ℝ) :=
  {p : Pair K // ((actualConductorData hC).candidateNorm (pairClass p):ℝ)<Y ∧
    (∃ I : NonzeroIntegralIdeal K,(I.val.absNorm:ℝ)≤L ∧ contentIdeal p=(I.val:NFFractionalIdeal K)) ∧
    ∀ v : InfinitePlace K, c₁*T≤archLocalHeight p v ∧ archLocalHeight p v≤c₂*T}

theorem boundedInvariantPair_count (hC : LocalConductorInput K)
    (negative : IsoClass K→Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (c₁ c₂ : ℝ) (h₁ : 0<c₁) :
    ∃ C : ℝ,0≤C ∧ ∀ Y L T : ℝ, 1≤L→0<T→
      Finite (BoundedInvariantPair hC Y L c₁ c₂ T) ∧
      (Nat.card (BoundedInvariantPair hC Y L c₁ c₂ T):ℝ)≤
        C*(sample ((actualConductorData hC).family negative) h Y).card*L^2 := by
  obtain ⟨C₁,hC₁,hbal⟩ := balancedPair_card_bound (K:=K) c₁ c₂ h₁
  obtain ⟨C₂,hC₂,hids⟩ := idealsOfNormLE_bound (K:=K)
  refine ⟨C₁*C₂,by positivity,?_⟩
  intro Y L T hL hT
  let S := sample ((actualConductorData hC).family negative) h Y
  let R := idealsOfNormLE (K:=K) L
  obtain ⟨hR,hcard⟩ := hids L hL
  let : Finite R := hR
  let : Fintype R := Fintype.ofFinite _
  let Q (p : ↥S × ↥R) := BalancedPair p.1.val p.2.val c₁ c₂ T
  have hf (p : ↥S × ↥R) := hbal p.1.val p.2.val T hT
  let (p : ↥S × ↥R) : Fintype (Q p) := @Fintype.ofFinite _ (hf p).1
  let f (p : BoundedInvariantPair hC Y L c₁ c₂ T) : Σ i, Q i :=
    ⟨(⟨pairClass p.val,(Set.Finite.mem_toFinset _).mpr p.property.1⟩,
        ⟨p.property.2.1.choose,p.property.2.1.choose_spec.1⟩),
      ⟨p.val,rfl,p.property.2.1.choose_spec.2,p.property.2.2⟩⟩
  have hi : Function.Injective f := by
    intro p q he
    exact Subtype.ext (congrArg (fun a : Σ i,Q i=>a.2.val) he)
  refine ⟨Finite.of_injective f hi,?_⟩
  have hn := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card (α:=Σ i,Q i),Fintype.card_sigma] at hn
  have hR' : (Fintype.card R:ℝ)≤C₂*L^2 := by
    rw [←Nat.card_eq_fintype_card]
    exact hcard
  calc
    _ ≤ ∑ p : ↥S × ↥R,(Fintype.card (Q p):ℝ) := by exact_mod_cast hn
    _ ≤ ∑ _ : ↥S × ↥R,C₁ := Finset.sum_le_sum fun p _=>by
      rw [←Nat.card_eq_fintype_card]
      exact (hf p).2
    _ = (S.card:ℝ)*(Fintype.card R)*C₁ := by simp [Fintype.card_prod,mul_comm]
    _ ≤ (S.card:ℝ)*(C₂*L^2)*C₁ := by gcongr
    _ = _ := by ring

end SelmerRank
