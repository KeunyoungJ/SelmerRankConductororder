import SelmerRank.ActualMean
import SelmerRank.PairSieveMoment
import SelmerRank.RawPairMoment

/-! The moment and finite cutoffs needed by the relative rank argument
follow from marked series convergence at the fixed field. -/
set_option autoImplicit false
noncomputable section
open Filter Asymptotics
open scoped NumberField Classical Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem actualHeightMoment_series (hA : MarkedSeriesConvergence K)
    (hC : LocalConductorInput K) (negative : IsoClass K → Bool)
    {s : ℝ} (hs : 1 < s) :
    Summable (heightMoment ((actualConductorData hC).family negative) correctedHeight s) :=
  (actualConductorData hC).heightMoment_of_markedConvergence negative
    powerSelmerFiniteness_proved.square hA hs

theorem actualFiniteCutoffs_series (hA : MarkedSeriesConvergence K) (hC : LocalConductorInput K)
    (negative : IsoClass K → Bool) : FiniteCutoffs ((actualConductorData hC).family negative) :=
  (actualConductorData hC).finiteCutoffs_of_markedConvergence negative powerSelmerFiniteness_proved
    hA

theorem actualDenominator_of_central_series (hA : MarkedSeriesConvergence K)
    (hC : LocalConductorInput K) (negative : IsoClass K → Bool)
    {γ c δ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hγ' : γ < 1/4)
    (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (hcentral : CountEstimate
      (fun X => ((centralSample ((actualConductorData hC).family negative) h correctedHeight X (X^(1+γ))).card : ℝ))
      c δ 1) :
    ∃ δ' : ℝ, 0 < δ' ∧ CountEstimate
      (fun X => ((sample ((actualConductorData hC).family negative) h X).card : ℝ)) c δ' 1 := by
  let W := actualConductorData hC
  let F := W.family negative
  let ε := γ/48
  have he : 0 < ε := by positivity
  have hS1 (E : IsoClass K) : selmerSize F 1 E = 1 := selmerPointFamily_one _ _ E
  have hb (E : IsoClass K) : selmerSize F 1 E ≤ 1 * (F.norm E : ℝ)^ε := by
    rw [hS1,one_mul]
    exact Real.one_le_rpow (by exact_mod_cast Nat.succ_le_of_lt (W.candidateNorm_pos E)) he.le
  have hM : Summable (heightMoment F correctedHeight (1+ε)) :=
    actualHeightMoment_series hA hC negative (by linarith)
  have hAxis := axisSample_isBigO_of_summable F h (show 0 < 1/2+ε by linarith) W.candidateNorm_pos
    (W.axisMoment_summable negative powerSelmerFiniteness_proved (show 1/2 < 1/2+ε by linarith))
  have hcent : CountEstimate (fun X => ∑ E ∈ centralSample F h correctedHeight X (X^(1+γ)),
      selmerSize F 1 E) c δ 1 := by
    have heq : (fun X => ∑ E ∈ centralSample F h correctedHeight X (X^(1+γ)), selmerSize F 1 E) =
        fun X => ((centralSample F h correctedHeight X (X^(1+γ))).card : ℝ) := by
      funext X
      simp [hS1]
    rwa [heq]
  obtain ⟨hd,hδ'⟩ := full_count_of_central F h correctedHeight
    (fun E => zero_le_one.trans (correctedHeight_one_le E)) W.candidateNorm_pos he.le
    (by norm_num : 0 ≤ (1:ℝ)) hγ (show ε < γ/24 by dsimp [ε]; linarith) hγ' hδ 1 hb hM hAxis hcent
  have heq : selmerSum F h 1 = fun X => ((sample F h X).card : ℝ) := by
    funext X
    change ∑ E ∈ sample F h X, selmerSize F 1 E = _
    simp [hS1]
  rw [heq] at hd
  exact ⟨_,hδ',hd⟩

end SelmerRank

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem pairSieveMoment_series (hA : MarkedSeriesConvergence K)
    (hC : LocalConductorInput K) {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b Z : ℝ, 1 ≤ b → 0 < Z → ∀ U : Finset (IsoClass K),
      (∀ E ∈ U, regularClass E = true ∧ b^12 * correctedHeight E ≤ Z) →
      ∑ E ∈ U, (b * ((conductorQuotientIdeal hC E).absNorm : ℝ))^s ≤ C * Z^(s-1/6) / b^9 := by
  let F := (actualConductorData hC).family (fun _ => false)
  let f := heightMoment F correctedHeight s
  have hm : Summable f := actualHeightMoment_series hA hC (fun _ => false) hs
  have hnn (E : IsoClass K) : 0 ≤ f E :=
    heightMoment_nonneg F correctedHeight (fun E => zero_le_one.trans (correctedHeight_one_le E)) s E
  let A := ((496:ℝ)^Module.finrank ℚ K)^s
  have ha : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A * ∑' E, f E,mul_nonneg ha (tsum_nonneg hnn),?_⟩
  intro b Z hb hZ U hu
  have hb' : 0 < b := zero_lt_one.trans_le hb
  calc
    _ ≤ ∑ E ∈ U, (A * Z^(s-1/6) / b^9) * f E :=
      Finset.sum_le_sum fun E hE => pairSieveTerm_le hC (fun _ => false) E
        (hu E hE).1 hs hb (hu E hE).2
    _ = (A * Z^(s-1/6) / b^9) * ∑ E ∈ U, f E := (Finset.mul_sum _ _ _).symm
    _ ≤ (A * Z^(s-1/6) / b^9) * ∑' E, f E :=
      mul_le_mul_of_nonneg_left (hm.sum_le_tsum U (fun E _ => hnn E)) (by positivity)
    _ = _ := by ring

end SelmerRank

set_option autoImplicit false
noncomputable section
open NumberField Filter
open scoped NumberField Classical nonZeroDivisors Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem rawPairMoment_fixed_excess_series (hA : MarkedSeriesConvergence K) (hC : LocalConductorInput K)
    {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a c : IntegralContent K) (Z : ℝ) (T : Finset (Pair K)),
      0 < Z →
      (∀ p ∈ T, p.val.1 ≠ 0 ∧ p.val.2 ≠ 0 ∧ inUnitRegion p ∧
        contentIdeal p = (a.val:NFFractionalIdeal K)*(c.val:NFFractionalIdeal K) ∧ pairHeightAt a p ≤ Z) →
      ∑ p ∈ T, (excessNorm c * ((conductorQuotientIdeal hC (pairClass p)).absNorm:ℝ))^s ≤
        C * Z^(s-1/6) / (excessNorm c)^9 := by
  obtain ⟨C,hC0,hbound⟩ := pairSieveMoment_series hA hC hs
  let w := (Units.torsionOrder K:ℝ)/2
  have hw : 0 ≤ w := by positivity
  refine ⟨w*C,mul_nonneg hw hC0,?_⟩
  intro a c Z T hZ hT
  let U := T.image pairClass
  let f := fun E : IsoClass K => (excessNorm c * ((conductorQuotientIdeal hC E).absNorm:ℝ))^s
  have hcard (E : IsoClass K) : ((T.filter fun p => pairClass p = E).card:ℝ) ≤ w := by
    have h := pairClassFiber_bound a c T (fun p hp => ⟨(hT p hp).1,(hT p hp).2.1,
      (hT p hp).2.2.1,(hT p hp).2.2.2.1⟩) E
    have hh : (2:ℝ)*((T.filter fun p => pairClass p = E).card:ℝ) ≤ Units.torsionOrder K := by exact_mod_cast h
    dsimp [w]
    linarith
  have hU (E : IsoClass K) (hE : E ∈ U) : regularClass E = true ∧
      (excessNorm c)^12 * correctedHeight E ≤ Z := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨ha,hb,_,hc,hz⟩ := hT p hp
    refine ⟨pair_regular p ha hb,?_⟩
    change (c.val.absNorm:ℝ)^12 * correctedHeight (Quotient.mk (scale K 2) p) ≤ Z
    rw [← pairHeightAt_eq a c p hc]
    exact hz
  change ∑ p ∈ T, f (pairClass p) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem pairClass hp)]
  calc
    _ = ∑ E ∈ U, ((T.filter fun p => pairClass p = E).card:ℝ) * f E := by
      apply Finset.sum_congr rfl
      intro E hE
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ E ∈ U, w*f E := Finset.sum_le_sum fun E _ =>
      mul_le_mul_of_nonneg_right (hcard E) (by dsimp [f,excessNorm]; positivity)
    _ = w * ∑ E ∈ U, f E := (Finset.mul_sum _ _ _).symm
    _ ≤ w * (C * Z^(s-1/6) / (excessNorm c)^9) :=
      mul_le_mul_of_nonneg_left (hbound (excessNorm c) Z (excessNorm_one_le c) hZ U hU) hw
    _ = _ := by ring

theorem rawPairMoment_series (hA : MarkedSeriesConvergence K) (hC : LocalConductorInput K)
    {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : IntegralContent K) (Z : ℝ) (T : Finset (Pair K))
      (excess : Pair K → IntegralContent K), 0 < Z →
      (∀ p ∈ T, p.val.1 ≠ 0 ∧ p.val.2 ≠ 0 ∧ inUnitRegion p ∧
        contentIdeal p = (a.val:NFFractionalIdeal K)*((excess p).val:NFFractionalIdeal K) ∧ pairHeightAt a p ≤ Z) →
      ∑ p ∈ T, (excessNorm (excess p) * ((conductorQuotientIdeal hC (pairClass p)).absNorm:ℝ))^s ≤
        C * Z^(s-1/6) := by
  obtain ⟨C,hC0,hbound⟩ := rawPairMoment_fixed_excess_series hA hC hs
  let f := fun c : IntegralContent K => 1 / (excessNorm c)^9
  have hf : Summable f := by
    simpa only [f,excessNorm,Real.rpow_ofNat] using
      (integralContent_norm_series (K := K) (s := 9) (by norm_num))
  have hf0 : ∀ c, 0 ≤ f c := fun c => by dsimp [f,excessNorm]; positivity
  refine ⟨C * ∑' c, f c,mul_nonneg hC0 (tsum_nonneg hf0),?_⟩
  intro a Z T excess hZ hT
  let U := T.image excess
  rw [← Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem excess hp)]
  calc
    _ ≤ ∑ c ∈ U, C * Z^(s-1/6) / (excessNorm c)^9 := by
      apply Finset.sum_le_sum
      intro c hc
      have hh := hbound a c Z (T.filter fun p => excess p = c) hZ (by
        intro p hp
        obtain ⟨hpT,rfl⟩ := Finset.mem_filter.mp hp
        exact hT p hpT)
      refine le_trans (le_of_eq ?_) hh
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    _ = C*Z^(s-1/6)*(∑ c ∈ U, f c) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      dsimp [f]
      ring
    _ ≤ C*Z^(s-1/6)*(∑' c, f c) :=
      mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun c _ => hf0 c)) (by positivity)
    _ = _ := by ring

end SelmerRank
