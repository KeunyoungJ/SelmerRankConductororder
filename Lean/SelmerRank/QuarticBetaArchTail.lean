import SelmerRank.QuarticBetaSiegelTruncation
import SelmerRank.QuarticArchTail

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Matrix.ProjGenLinGroup MulOpposite NumberField MeasureTheory
open scoped Classical NumberField nonZeroDivisors MatrixGroups Topology ENNReal Pointwise

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem quarticArchArithmeticGroup_eq :
    quarticArchArithmeticGroup K = (quarticAdjointIntegralGroup K).map quarticRationalArchMap := by
  have he (a : GL (Fin 2) K) : quarticRationalArchMap (op (ProjGenLinGroup.mk a)) = quarticArchMap (op a) := by
    funext v
    change op (ProjGenLinGroup.map _ (ProjGenLinGroup.mk a)) = _
    rw [ProjGenLinGroup.map_mk]
    rfl
  have hm (a : GL (Fin 2) K) : op (ProjGenLinGroup.mk a) ∈ quarticAdjointIntegralGroup K ↔
      op a ∈ globalQuarticIntegralSubgroup K := by
    change (∀ v : FinitePrime K, rationalQuarticLocalMap v (op (ProjGenLinGroup.mk a)) ∈ localQuarticU v) ↔ _
    simp_rw [rationalQuarticLocalMap_mk,localQuarticU_mem_mk]
    rfl
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,(hm x.unop).mpr hx,he _⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha⟩ := ProjGenLinGroup.mk_surjective x.unop
    have heq : op (ProjGenLinGroup.mk a)=x := unop_injective ha
    rw [←heq] at hx ⊢
    exact ⟨_,(hm a).mp hx,(he a).symm⟩

theorem quarticBetaArchGroup_orbit_cover (q : QuarticAdelicClass K) :
    ∃ D : Finset (QuarticArchGroup K), ∀ x y : QuarticArchSpace K,
      x ∈ MulAction.orbit (quarticArchArithmeticGroup K) y →
        ∃ d : D, x ∈ MulAction.orbit (quarticBetaArchGroup q) (d.val • y) := by
  obtain ⟨D,hD⟩ := quarticBetaGroup_finite_cosets q
  refine ⟨D.image quarticRationalArchMap,?_⟩
  rw [quarticArchArithmeticGroup_eq]
  rintro _ y ⟨⟨_,γ,hγ,rfl⟩,rfl⟩
  obtain ⟨d,hd,hm⟩ := hD γ hγ
  refine ⟨⟨_,Finset.mem_image_of_mem _ hd⟩,⟨_,γ*d⁻¹,hm,rfl⟩,?_⟩
  change quarticRationalArchMap (γ*d⁻¹) • (quarticRationalArchMap d • y) =
    quarticRationalArchMap γ • y
  rw [←mul_smul,←map_mul,inv_mul_cancel_right]

end SelmerRank
end

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- The tail bound on the actual beta-group fundamental domain. The fixed
cardinality m comes from the finite right-coset cover and is independent of
height, cutoff, representatives, and window. -/
theorem quarticBetaArchTail_average_powerSaving (Q : QuarticAdelicClass K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K→Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (a b ρ B c₁ c₂ : ℝ)
    (ha : 0<a) (ha' : a<1/4) (hb : 0<b) (hba : b≤a/2) (hb' : b<1/18)
    (hρ : 0<ρ) (hρ' : 5*ρ<b/48)
    (hsave : b*(5+1/6)<(5/6:ℝ)*a/8) (hB : 0<B) (hc : 0<c₁) :
    ∃ m : ℕ, ∃ M Z₀ η : ℝ,0≤M ∧ 2≤Z₀ ∧ 0<η ∧ η<5/6 ∧ ∀ Z≥Z₀,∀ T>0,
      ∀ (F W : Set (QuarticArchGroup K)) (_hF : IsFundamentalDomain (quarticBetaArchGroup Q) F (quarticArchHaarMeasure K))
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
      ∫⁻ g in F,((S g).card:ℝ≥0∞) ∂(quarticArchHaarMeasure K) ≤
        ENNReal.ofReal (M*Z^(5/6-η))*((quarticArchHaarMeasure K) F+((m:ℝ≥0∞)*(24:ℝ≥0∞)^(Fintype.card (InfinitePlace K)))*(quarticArchHaarMeasure K) W⁻¹) := by
  let μ := quarticArchHaarMeasure K
  let : Countable (quarticBetaArchGroup Q) := quarticBetaArchGroup_countable Q
  obtain ⟨D,hD⟩ := quarticBetaArchGroup_orbit_cover Q
  obtain ⟨M₁,Z₁,hM₁,hZ₁,hpt⟩ := quartic_largeBadIdeal_point_bound (K:=K) b ρ hb hb' hρ hρ'
  obtain ⟨M₂,Z₂,η₂,hM₂,hZ₂,hη₂,hη₂',horb⟩ := quartic_smallBadTailOrbits_powerSaving
    hBW hA hC hS hP negative h C hf a b B c₁ c₂ ha ha' hb.le hba hsave hB hc
  let η := min (b/48) η₂
  refine ⟨D.card,max M₁ M₂,max Z₁ Z₂,η,le_trans hM₁.le (le_max_left _ _),hZ₁.trans (le_max_left _ _),
    lt_min (by positivity) hη₂,(min_le_right _ _).trans_lt hη₂',?_⟩
  intro Z hZ T hT F W hF hW r hr u hrep S hl hs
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
  let O := QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T
  let : Fintype O := Fintype.ofFinite _
  let r' : O × D → QuarticArchSpace K := fun p => r p.1
  let u' : O × D → QuarticArchGroup K := fun p => p.2.val * u p.1
  let N := ((quarticDeltaStarData.largeBadIdealBox (K:=K)
    (Z^((1/6+ρ)/(Module.finrank ℚ K:ℝ))) (Z^b)).ncard:ℝ≥0∞)
  let J := (24:ℝ≥0∞)^(Fintype.card (InfinitePlace K))
  have hpoint := quartic_largeBadIdealBox_finite (K:=K)
    (Z^((1/6+ρ)/(Module.finrank ℚ K:ℝ))) (Z^b) (by positivity)
  have hstab (p : O × D) := quarticArchStabilizer_bound (r' p) (hr p.1)
  refine le_trans (pointOrbit_integral_le (quarticBetaArchGroup Q) μ hF r' u' W hW
    (fun p => (hstab p).1) J N (fun p => by unfold J; exact_mod_cast (hstab p).2)
    (fun g => ((S g).card:ℝ≥0∞)) ?_) ?_
  swap
  · change N * μ F + _ ≤ ENNReal.ofReal _ * (μ F + ((D.card:ℝ≥0∞) * J)*μ W⁻¹)
    rw [mul_add,←_root_.mul_assoc,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,
      _root_.mul_assoc (Fintype.card O:ℝ≥0∞)]
    apply add_le_add
    · apply mul_le_mul' _ le_rfl
      exact_mod_cast (ENNReal.ofReal_le_ofReal h1)
    · apply mul_le_mul' _ le_rfl
      apply mul_le_mul' _ le_rfl
      rw [Nat.card_eq_fintype_card (α:=O)] at h2
      exact_mod_cast (ENNReal.ofReal_le_ofReal h2)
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
      exact hpoint.mem_toFinset.mpr (hl g hg x hxm hb))
    rw [←Set.ncard_eq_toFinset_card _ hpoint] at he
    dsimp [N]
    exact_mod_cast he
  have h₂ : (S₂.card:ℝ≥0∞)≤∑ p : O × D,
      orbitWindowCount (quarticBetaArchGroup Q) (r' p) (u' p) g W := by
    have hpre (x : ↥S₂) := hs g hg x.val (Finset.mem_filter.mp x.property).1 (Finset.mem_filter.mp x.property).2
    choose hx hs' hw using hpre
    let i (x : ↥S₂) : O := Quotient.mk _ ⟨⟨x.val,hx x⟩,hs' x⟩
    have ho (x : ↥S₂) : quarticArchEmbedding (integralQuartic x.val) ∈
        MulAction.orbit (quarticArchArithmeticGroup K) (u (i x) • r (i x)) := by
      rw [←hrep (i x),quarticArchArithmetic_orbit_iff]
      exact Quotient.exact (Quotient.out_eq (i x)).symm
    choose d hd using fun x => hD _ _ (ho x)
    refine card_le_orbitWindowCount_sum (quarticBetaArchGroup Q) S₂ r' u'
      (fun x=>quarticArchEmbedding (integralQuartic x.val))
      ((quarticArchEmbedding_injective.comp integralQuartic_injective).comp Subtype.val_injective)
      (fun x => (i x,d x)) g W ?_ hw
    intro x
    change _ ∈ MulAction.orbit (quarticBetaArchGroup Q) (((d x).val * u (i x)) • r (i x))
    rw [mul_smul]
    exact hd x
  rw [←hsum,Nat.cast_add]
  exact add_le_add h₁ h₂

end SelmerRank
end
