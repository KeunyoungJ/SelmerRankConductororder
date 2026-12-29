import SelmerRank.MomentBound

set_option autoImplicit false
noncomputable section
open Filter Asymptotics
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- The weight in the marked series. Values at the two excluded marked points
are zero, so the sum is indexed by all K. -/
def markedSeriesWeight (τ s : ℝ) (u : K) : ℝ :=
  if u ≠ 0 ∧ u ≠ 1 then Height.mulHeight₁ u ^ (s-2*s*τ) / markedRadical u ^ s else 0

def spacingHeight (τ : ℝ) (u : K) : ℝ :=
  markedRadical u / Height.mulHeight₁ u ^ (1-2*τ)

theorem spacingHeight_pos (τ : ℝ) (u : K) : 0 < spacingHeight τ u :=
  div_pos (primeSetNorm_pos _) (Real.rpow_pos_of_pos (Height.mulHeight₁_pos _) _)

theorem markedSeriesWeight_eq (τ s : ℝ) {u : K} (hu : u ≠ 0 ∧ u ≠ 1) :
    markedSeriesWeight τ s u = 1 / spacingHeight τ u ^ s := by
  rw [markedSeriesWeight,ite_eq_left hu,spacingHeight,
    Real.div_rpow (show 0 ≤ markedRadical u from (primeSetNorm_pos _).le)
      (Real.rpow_nonneg (Height.mulHeight₁_nonneg u) (1-2*τ)),one_div_div,
    ← Real.rpow_mul (Height.mulHeight₁_nonneg _)]
  congr 2
  ring

theorem markedSeriesWeight_nonneg (τ s : ℝ) (u : K) : 0 ≤ markedSeriesWeight τ s u := by
  unfold markedSeriesWeight
  split
  · exact div_nonneg (Real.rpow_nonneg (Height.mulHeight₁_nonneg _) _)
      (Real.rpow_nonneg (primeSetNorm_pos _).le _)
  · exact le_rfl

/-- The remaining spacing obligation, for all choices required by the
moment argument. In particular, this is a project proof obligation. -/
def MarkedSeriesConvergence (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (s τ : ℝ), 1 < s → 0 < τ → τ < (s-1)/(12*s) →
    Summable (markedSeriesWeight (K := K) τ s)

private theorem moment_weight_transfer {H N P R Q C D s τ : ℝ}
    (hH : 0 < H) (hN : 0 < N) (hP : 0 < P) (hR : 0 < R) (hQ : 0 < Q)
    (hC : 0 < C) (hD : 0 < D) (hs : 1 < s)
    (hheight : P ≤ D*H)
    (hbound : H^(1/6:ℝ)/N ≤ C*P/(R*Q)) :
    H^(1/6:ℝ)/N^s * P^((s-1)/6-2*s*τ) ≤
      (D^((s-1)/6)*C^s) * (P^(s-2*s*τ)/R^s) * (1/Q^s) := by
  let a := (s-1)/6
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hp : P^a ≤ D^a * H^a := by
    have hh := Real.rpow_le_rpow hP.le hheight ha
    rwa [Real.mul_rpow hD.le hH.le] at hh
  have h₁ : (H^(1/6:ℝ)/N)^s ≤ (C*P/(R*Q))^s :=
    Real.rpow_le_rpow (by positivity) hbound (by linarith)
  rw [Real.div_rpow (by positivity) hN.le,
    ← Real.rpow_mul hH.le,
    Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow hC.le hP.le,Real.mul_rpow hR.le hQ.le] at h₁
  have h₂ : H^(1/6:ℝ) * H^a = H^((1/6:ℝ)*s) := by
    rw [← Real.rpow_add hH,show (1/6:ℝ)+a = (1/6:ℝ)*s by dsimp [a]; ring]
  have h₃ : H^(1/6:ℝ)/N^s * P^a ≤
      D^a * (C^s * P^s / (R^s*Q^s)) := by
    calc
      _ ≤ H^(1/6:ℝ)/N^s * (D^a * H^a) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = D^a * (H^((1/6:ℝ)*s)/N^s) := by rw [← h₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  change H^(1/6:ℝ)/N^s * P^(a-2*s*τ) ≤ _
  rw [Real.rpow_sub hP]
  calc
    _ = (H^(1/6:ℝ)/N^s * P^a) / P^(2*s*τ) := by ring
    _ ≤ (D^a*(C^s*P^s/(R^s*Q^s)))/P^(2*s*τ) :=
      div_le_div_of_nonneg_right h₃ (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hP]
      dsimp [a]
      ring

namespace WildExponents

variable (W : WildExponents K) (negative : IsoClass K → Bool)

theorem heightMoment_of_markedSeries (hfin : SquareSelmerFiniteness K)
    {s τ : ℝ} (hs : 1 < s) (_hτ : 0 < τ) (hτ' : τ < (s-1)/(12*s))
    (hseries : Summable (markedSeriesWeight (K := K) τ s)) :
    Summable (heightMoment (W.family negative) correctedHeight s) := by
  let ξ := (s-1)/6-2*s*τ
  have hξ : 0 < ξ := by
    have h := (lt_div_iff₀ (by positivity : 0 < 12*s)).mp hτ'
    dsimp [ξ]
    linarith
  obtain ⟨C,hC,hbound⟩ := W.height_ratio_bound
  obtain ⟨B,hB,hcard⟩ := marked_fiber_bound hfin hξ
  let D := Height.mulHeight₁ (-4/27 : K)
  have hD : 0 < D := Height.mulHeight₁_pos _
  let A := D^((s-1)/6) * C^s
  have hA : 0 ≤ A := by positivity
  let key (E : IsoClass K) := (markedRatio E, outsideTwistSupport E)
  let f := heightMoment (W.family negative) correctedHeight s
  let q (L : Finset (FinitePrime K)) := 1/primeSetNorm L ^ s
  have hq (L : Finset (FinitePrime K)) : 0 ≤ q L :=
    div_nonneg zero_le_one (Real.rpow_nonneg (primeSetNorm_pos L).le _)
  have hqsum : Summable q := by
    apply (primeSubset_series (K := K) hs (by norm_num : (0:ℝ) ≤ 1)).congr
    intro L
    dsimp [q,primeSetNorm]
    rw [real_rpow_prod _ _ (fun v _ => (primeNorm_pos v).le),Finset.prod_div_distrib]
    simp
  let g (z : K × Finset (FinitePrime K)) := B*A*(markedSeriesWeight τ s z.1*q z.2)
  have hg : ∀ z, 0 ≤ g z := fun z =>
    mul_nonneg (mul_nonneg hB hA) (mul_nonneg (markedSeriesWeight_nonneg τ s _) (hq _))
  have hgSum : Summable g :=
    (hseries.mul_of_nonneg hqsum (markedSeriesWeight_nonneg τ s) hq).mul_left _
  apply summable_of_fiber_sum_le key f g (fun E => heightMoment_nonneg _
    _ (fun E => zero_le_one.trans (correctedHeight_one_le E)) _ E) hg hgSum
  intro z T hT
  let V := T.filter (fun E => regularClass E = true)
  have hv (E : IsoClass K) (hE : E ∈ V) : regularClass E = true ∧ key E = z :=
    ⟨(Finset.mem_filter.mp hE).2,hT E (Finset.mem_filter.mp hE).1⟩
  have hV : ∑ E ∈ T, f E = ∑ E ∈ V, f E := by
    dsimp [V]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro E _
    by_cases h : regularClass E = true
    · simp [h]
    · have he : regularClass E = false := Bool.eq_false_iff.mpr h
      simp [f,heightMoment,he]
  rw [hV]
  have hcard' := hcard z.1 z.2 V (fun E hE =>
    ⟨(hv E hE).1,congrArg Prod.fst (hv E hE).2,congrArg Prod.snd (hv E hE).2⟩)
  let P := Height.mulHeight₁ z.1
  have hP : 0 < P := Height.mulHeight₁_pos _
  have hpoint (E : IsoClass K) (hE : E ∈ V) :
      f E * P^ξ ≤ A*(markedSeriesWeight τ s z.1*q z.2) := by
    have he := (hv E hE).1
    have hkey := (hv E hE).2
    have hu : markedRatio E = z.1 := congrArg Prod.fst hkey
    have hL : outsideTwistSupport E = z.2 := congrArg Prod.snd hkey
    have hu' : z.1 ≠ 0 ∧ z.1 ≠ 1 := hu ▸ markedRatio_regular E he
    have hh := moment_weight_transfer
      (zero_lt_one.trans_le (correctedHeight_one_le E))
      (by exact_mod_cast W.candidateNorm_pos E : 0 < (W.candidateNorm E : ℝ))
      (Height.mulHeight₁_pos (markedRatio E)) (primeSetNorm_pos (markedRadicalSupport (markedRatio E)))
      (primeSetNorm_pos (outsideTwistSupport E)) hC hD hs (markedRatio_height_le E) (hbound E he)
      (τ := τ)
    rw [hu,hL] at hh
    simpa [f,heightMoment,he,WildExponents.family,selmerPointFamily,P,ξ,A,
      markedSeriesWeight,hu',q,markedRadical,mul_assoc] using hh
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hP ξ)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ V, A*(markedSeriesWeight τ s z.1*q z.2) := Finset.sum_le_sum hpoint
    _ = (V.card : ℝ)*(A*(markedSeriesWeight τ s z.1*q z.2)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (B*P^ξ)*(A*(markedSeriesWeight τ s z.1*q z.2)) :=
      mul_le_mul_of_nonneg_right hcard' (mul_nonneg hA (mul_nonneg (markedSeriesWeight_nonneg _ _ _) (hq _)))
    _ = _ := by dsimp [g]; ring

theorem heightMoment_of_markedConvergence (hfin : SquareSelmerFiniteness K)
    (hseries : MarkedSeriesConvergence K) {s : ℝ} (hs : 1 < s) :
    Summable (heightMoment (W.family negative) correctedHeight s) := by
  let τ := (s-1)/(24*s)
  have hτ : 0 < τ := div_pos (sub_pos.mpr hs) (by positivity)
  have ht : τ < (s-1)/(12*s) := by
    have hh : (s-1)/(12*s) = 2*τ := by dsimp [τ]; ring
    linarith
  exact W.heightMoment_of_markedSeries negative hfin hs hτ ht (hseries s τ hs hτ ht)

theorem finiteCutoffs_of_markedConvergence (hfin : PowerSelmerFiniteness K)
    (hseries : MarkedSeriesConvergence K) : FiniteCutoffs (W.family negative) :=
  W.finiteCutoffs_of_regular_series negative hfin (by norm_num : 1 < (2:ℝ))
    (W.heightMoment_of_markedConvergence negative hfin.square hseries (by norm_num))

theorem populated_of_finiteCutoffs (h : FiniteCutoffs (W.family negative)) :
    Populated (W.family negative) h := by
  let p : Pair K := ⟨(1,0),by norm_num⟩
  let E : IsoClass K := Quotient.mk (scale K 2) p
  filter_upwards [eventually_gt_atTop (W.candidateNorm E : ℝ)] with X hX
  exact ⟨E,by simpa [sample,WildExponents.family,selmerPointFamily] using hX⟩

theorem meanGoal_of_markedConvergence_and_central (hfin : PowerSelmerFiniteness K)
    (hseries : MarkedSeriesConvergence K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C) (hG : GeometricMultiplicationInput K)
    (hgood : ∀ E v, W.exponent E v = 0 → GoodAt v (shortCurve E.out))
    (hdiv : GoodDivisionFibers K) (hI : LocalInertiaCriterion K)
    {γ c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hγ : 0 < γ) (hγ' : γ < 1/4)
    (hcentral : ∀ h : FiniteCutoffs (W.family negative), ∀ m : ℕ, 1 ≤ m → m ≤ 5 →
      CountEstimate (fun X => ∑ E ∈ centralSample (W.family negative) h correctedHeight X (X^(1+γ)),
        selmerSize (W.family negative) m E) c δ (meanCoefficient m)) :
    MeanGoal (W.family negative) :=
  W.meanGoal_of_regular_series_and_central negative hfin C hf hG hgood hdiv hI
    hc hδ hγ hγ' (ε := γ/48) (by positivity) (by linarith)
    (W.heightMoment_of_markedConvergence negative hfin.square hseries (by linarith)) hcentral

end WildExponents
end SelmerRank
