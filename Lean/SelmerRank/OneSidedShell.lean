import SelmerRank.OneSidedRank
import SelmerRank.CenteredRelativeRank

/-! One-sided dyadic estimates with the original integral-pair normalization.
Only the upper error is used in summing dyadic shells. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
noncomputable section
open Filter Asymptotics NumberField
open scoped Topology Classical NumberField

namespace SelmerRank.OneSidedRank
variable {K : Type} [Field K] [NumberField K]

/-- The implicit constants may depend on the test. -/
def RawUpper (hC : LocalConductorInput K) (m : ℕ) (U : ℝ → IsoClass K → ℝ) : Prop :=
  ∃ b C Z₀ : ℝ, 0 < b ∧ b < 5/6 ∧ 0 ≤ C ∧ 2 ≤ Z₀ ∧
    ∀ X Z : ℝ, 0 < X → Z₀ ≤ Z → Centered.rawDifference hC m m U X Z ≤ C*Z^b

def ShellUpper (F : Family K) (h : FiniteCutoffs F) (f : ℝ → IsoClass K → ℝ) : Prop :=
  ∃ b C Z₀ : ℝ, 0 < b ∧ b < 5/6 ∧ 0 ≤ C ∧ 2 ≤ Z₀ ∧
    ∀ X Z : ℝ, 0 < X → Z₀ ≤ Z → shellSum F h f X Z ≤ C*Z^b

section Torsion
variable (hC : LocalConductorInput K) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (negative : IsoClass K → Bool)
local notation "F₀" => WildExponents.family (actualConductorData hC) negative
variable (h : FiniteCutoffs ((actualConductorData hC).family negative))

include hred hI hf in
theorem increment_error {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (U : ℝ → IsoClass K → ℝ) (hU : ∀ X E, |U X E| ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X Z : ℝ, 0 < X → 2 ≤ Z →
      |shellSum F₀ h (fun X E => U X E*classExactOrderCount m E) X Z -
        shellSum F₀ h (fun X E => U X E*selmerIncrement F₀ m E) X Z| ≤ B*Z^(7/12:ℝ) := by
  by_cases h₄ : m=4
  · subst m
    have he := actualExactOrder_four_shell_error_actualMultiplication hC hred hI C hf
      negative h U hU (ε:=1/12) (by norm_num)
    rwa [show (1/2+1/12:ℝ) = 7/12 by norm_num] at he
  have hp : m.Prime := by interval_cases m <;> first | contradiction | decide
  have hfin := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) negative C hf
    (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).1
  refine ⟨0,le_rfl,fun X Z _ _ => ?_⟩
  rw [zero_mul,abs_nonpos_iff,sub_eq_zero]
  apply Finset.sum_congr rfl
  intro E _
  let : Finite (SelmerClasses (shortCurve E.out) m) := hfin m (by omega) hm' E
  change U X E * classExactOrderCount m E = U X E * selmerIncrement F₀ m E
  rw [exactOrderCount_increment_prime_actual hC negative m hp h₄ E]

include hred hI hf in
theorem shell_of_raw {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (U : ℝ → IsoClass K → ℝ) (hU : ∀ X E, |U X E| ≤ 1) (hu : RawUpper hC m U) :
    ShellUpper F₀ h (testedIncrement F₀ m m U) := by
  obtain ⟨b,B,Y,hb,hb',hB,hY,hu⟩ := hu
  obtain ⟨D,hD,hd⟩ := increment_error hC hred hI C hf negative h hm hm' U hU
  obtain ⟨A,hA,ha⟩ := exactOrder_torsionFree_shell_error_actualMultiplication
    hC hred hI C hf negative h hm hm' U hU
  let c := max b (7/12)
  let w := 2/(Units.torsionOrder K:ℝ)
  have hw : 0 ≤ w := by unfold w; positivity
  refine ⟨c,w*B+(A+D),Y,hb.trans_le (le_max_left _ _),max_lt hb' (by norm_num),
    by positivity,hY,?_⟩
  intro X Z hX hZ
  have h1 : 1 ≤ Z := by linarith
  have hr := mul_le_mul_of_nonneg_left (hu X Z hX hZ) hw
  change 2/(Units.torsionOrder K:ℝ)*Centered.rawDifference hC m m U X Z ≤ w*(B*Z^b) at hr
  rw [←Centered.raw_eq hC negative h m m U X Z (by linarith)] at hr
  have he : testedIncrement F₀ m m U = fun X E => U X E * selmerIncrement F₀ m E -
      (m:ℝ) * U X E := by
    funext X E
    unfold testedIncrement
    ring
  rw [he,shellSum_sub,shellSum_const_mul,add_mul]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _)) (mul_nonneg hw hB))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (le_max_right _ _))
      (add_nonneg hA hD)))
  have hd' := (abs_le.mp (hd X Z hX (hY.trans hZ))).1
  have ha' := (abs_le.mp (ha X Z hX (hY.trans hZ))).2
  linarith only [hd',ha',hr]

end Torsion

section Dyadic
variable (F : Family K) (h : FiniteCutoffs F)

theorem cumulative {f : ℝ → IsoClass K → ℝ} (hs : ShellUpper F h f)
    (M : ℝ) (hM : 0 < M) (hNH : ∀ E, (F.norm E:ℝ) ≤ M*correctedHeight E)
    (w : IsoClass K → ℝ) (hw : ∀ X E, |f X E| ≤ w E) :
    ∃ b A : ℝ, 0 < b ∧ b < 5/6 ∧ 0 ≤ A ∧ ∀ X Z : ℝ, 0 < X → 1 ≤ Z →
      regularTestSum F h f X Z ≤ A*Z^b := by
  obtain ⟨b,C,Y,hb,hb',hC,hY,hs⟩ := hs
  let T := heightSample F h M (2*Y)
  let B := ∑ E ∈ T, w E
  have hw0 E := (abs_nonneg _).trans (hw 1 E)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun E _ => hw0 E)
  have htwo : 1 < (2:ℝ)^b := Real.one_lt_rpow (by norm_num) hb
  let A := B + C/((2:ℝ)^b-1)
  have hA : B ≤ A := le_add_of_nonneg_right (div_nonneg hC (by linarith))
  have hAC : C+A ≤ A*(2:ℝ)^b := by
    have hmul := mul_le_mul_of_nonneg_right
      (show C/((2:ℝ)^b-1) ≤ A from le_add_of_nonneg_left hB) (sub_nonneg.mpr htwo.le)
    rw [div_mul_cancel₀ _ (by linarith)] at hmul
    linarith
  refine ⟨b,A,hb,hb',hB.trans hA,?_⟩
  intro X Z hX hZ
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt Z (by norm_num : (1:ℝ) < 2)
  induction n generalizing Z with
  | zero => rw [pow_zero] at hn; exact (not_lt.mpr hZ hn).elim
  | succ n ih =>
    by_cases hz : Z ≤ 2*Y
    · have hsub : centralSample F h correctedHeight X Z ⊆ T := by
        intro E he
        have hh := (Finset.mem_filter.mp he).2.2
        exact (heightSample_mem F h M hM hNH (by linarith) E).mpr (hh.le.trans hz)
      exact (Finset.sum_le_sum (s:=centralSample F h correctedHeight X Z) fun E _ =>
        (le_abs_self _).trans (hw X E)).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun E _ _ => hw0 E)).trans
          (hA.trans (le_mul_of_one_le_right (hB.trans hA) (Real.one_le_rpow hZ hb.le))))
    rw [pow_succ] at hn
    have hi := ih (Z/2) (by linarith) ((div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr hn)
    have hd := hs X (Z/2) hX (by linarith)
    have he := regularTestSum_shell F h f X (Z/2) (by linarith)
    change _ = shellSum F h f X (Z/2) at he
    rw [mul_div_cancel₀ Z (by norm_num : (2:ℝ) ≠ 0)] at he
    have hhalf : 0 < Z/2 := by linarith
    have hpow : (2:ℝ)^b * (Z/2)^b = Z^b := by
      rw [←Real.mul_rpow (by norm_num) hhalf.le,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have hbound := mul_le_mul_of_nonneg_right hAC (Real.rpow_nonneg hhalf.le b)
    rw [mul_assoc A,hpow] at hbound
    linarith only [hd,hi,hbound,he]

theorem moving {f : ℝ → IsoClass K → ℝ} (hs : ShellUpper F h f)
    (M : ℝ) (hM : 0 < M) (hNH : ∀ E, (F.norm E:ℝ) ≤ M*correctedHeight E)
    (w : IsoClass K → ℝ) (hw : ∀ X E, |f X E| ≤ w E) :
    ∃ γ d : ℝ, 0 < γ ∧ γ < 1/4 ∧ 0 < d ∧
      (fun X => max (regularTestSum F h f X (X^(1+γ))) 0)
        =O[atTop] fun X : ℝ => X^(5/6-d) := by
  obtain ⟨b,A,hb,hb',hA,ha⟩ := cumulative F h hs M hM hNH w hw
  let γ := min (1/8) ((5/6-b)/2)
  have hγ : 0 < γ := lt_min (by norm_num) (by linarith)
  have hγ₁ : γ ≤ 1/8 := min_le_left _ _
  have hγ₂ : γ ≤ (5/6-b)/2 := min_le_right _ _
  have hd : 0 < 5/6 - (1+γ)*b := by nlinarith
  refine ⟨γ,_,hγ,by linarith,hd,IsBigO.of_bound A ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  have hpos : 0 < X := by linarith
  rw [Real.norm_of_nonneg (le_max_right _ _),Real.norm_of_nonneg (by positivity),
    sub_sub_cancel,Real.rpow_mul hpos.le]
  exact max_le (ha X _ hpos (Real.one_le_rpow hX (by positivity))) (by positivity)

end Dyadic

section Transfer
variable (hC : LocalConductorInput K)
    (hA : ClosedPointSupportBound K)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (negative : IsoClass K → Bool)
local notation "F₀" => WildExponents.family (actualConductorData hC) negative
local notation "h₀" => actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative

include hred hI hf in
theorem full {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (U : ℝ → IsoClass K → ℝ) (hU : ∀ X E, |U X E| ≤ 1) (hu : RawUpper hC m U) :
    ∃ d : ℝ, 0 < d ∧ ∃ g : ℝ → ℝ,
      (∀ X, ∑ E ∈ sample F₀ h₀ X, testedIncrement F₀ m m U X E ≤ g X) ∧
      g =O[atTop] fun X : ℝ => X^(5/6-d) := by
  let W := actualConductorData hC
  let F := W.family negative
  let f := testedIncrement F m m U
  have hS := shell_of_raw hC hred hI C hf negative h₀ hm hm' U hU hu
  have hw (X : ℝ) (E : IsoClass K) : |f X E| ≤ |selmerIncrement F m E - m| := by
    rw [show f X E = U X E * (selmerIncrement F m E - m) from rfl,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hU X E)
  obtain ⟨γ,d,hγ,hγ',hd,he⟩ := moving F h₀ hS ((496:ℝ)^Module.finrank ℚ K)
    (by positivity) (conductor_le_height hC) _ hw
  let ε := γ/48
  have hε : 0 < ε := by positivity
  obtain ⟨B,hB,hb⟩ := (actualUniformSelmer_bounds_of_local_inertia W negative C hf
    (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).2 ε hε
  have hhigh := testedIncrement_tail F (selmerPointFamily_one _ _) hm hm' hU
    (fun X => highSample F h₀ correctedHeight X (X^(1+γ)))
    (g:=fun X : ℝ => X^(5/6-γ/6+2*ε))
    (fun j hj hj' => weighted_high_isBigO F h₀ correctedHeight
      (fun E => zero_le_one.trans (correctedHeight_one_le E)) W.candidateNorm_pos hε.le hB j
      (hb j hj hj') (actualHeightMoment (fixedExtension_of_supportBound hA) hC negative (by linarith)))
  have haxis := testedIncrement_tail F (selmerPointFamily_one _ _) hm hm' hU (axisSample F h₀)
    (g:=fun X : ℝ => X^(1/2+2*ε))
    (fun j hj hj' => weighted_axes_isBigO F h₀ hε.le hB j (hb j hj hj')
      (axisSample_isBigO_of_summable F h₀ (by linarith) W.candidateNorm_pos
        (W.axisMoment_summable negative powerSelmerFiniteness_proved (by linarith))))
  let δ := min d (γ/12)
  have hδ : δ ≤ γ/12 := min_le_right _ _
  have hδ' : δ ≤ d := min_le_left _ _
  have hm0 := he.trans (power_isBigO (show 5/6-d ≤ 5/6-δ by linarith))
  have hh := hhigh.trans (power_isBigO (show 5/6-γ/6+2*ε ≤ 5/6-δ by unfold ε; linarith))
  have hx := haxis.trans (power_isBigO (show 1/2+2*ε ≤ 5/6-δ by unfold ε; linarith))
  refine ⟨δ,lt_min hd (by positivity),_,?_,(hm0.add hh).add hx⟩
  intro X
  rw [sum_split_height F h₀ correctedHeight _ X (X^(1+γ))]
  exact add_le_add (add_le_add (le_max_left _ _) le_rfl) le_rfl

end Transfer

section Moment
variable (hC : LocalConductorInput K)
    (hBW : BarroeroWidmerInput) (hA : ClosedPointSupportBound K)
    (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (negative : IsoClass K → Bool)
local notation "F₀" => WildExponents.family (actualConductorData hC) negative
local notation "h₀" => actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC negative

include hBW hS hP hred hI hf in
theorem upperMoment {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (U : ℝ → IsoClass K → ℝ) (hU : ∀ X E, |U X E| ≤ 1) (hu : RawUpper hC m U)
    (μ σ : ℝ) (u : IsoClass K → ℝ)
    (ht : Tendsto (weightAverage F₀ h₀ U) atTop (𝓝 μ))
    (he : ∀ E, u E-σ = selmerIncrement F₀ m E - m) :
    Upper (weightAverage F₀ h₀ (fun X E => U X E * u E)) (σ * μ) := by
  obtain ⟨d,hd,g,hg,ho⟩ := full hC hA hred hI C hf negative hm hm' U hU hu
  obtain ⟨a,ha,hden⟩ := actualUnweightedDenominator hBW (fixedExtension_of_supportBound hA)
    hC hS hP negative h₀
  have hnum : CountEstimate g (centralCountConstant hC) d 0 := by
    simpa [CountEstimate] using ho
  have hh := ratio_error (centralCountConstant_positive hC hS) (lt_min ha hd)
    (hden.weaken (min_le_left _ _)) (hnum.weaken (min_le_right _ _))
  simp only [sub_zero] at hh
  have ht' := (PowerZero.tendsto ⟨_,lt_min ha hd,hh⟩).add (ht.const_mul σ)
  rw [zero_add] at ht'
  intro r hr
  filter_upwards [ht'.eventually_lt_const hr] with X hX
  apply lt_of_le_of_lt _ hX
  have he' : (fun E => U X E * u E) =
      fun E => testedIncrement F₀ m m U X E + σ*U X E := by
    funext E
    rw [testedIncrement,←he]
    ring
  change mean (sample F₀ h₀ X) (fun E => U X E * u E) ≤ _
  rw [he',mean_add,mean_mul]
  exact add_le_add (div_le_div_of_nonneg_right (hg X) (by positivity)) le_rfl

end Moment

theorem cellLimit {F : Family K} {h : FiniteCutoffs F} {I : Type} (P : SampleCells K I)
    (hne : Populated F h) (h1 : P.LowerCounts F h (fun _ => 1) 1) (i : I) :
    Tendsto (weightAverage F h (fun X E => ind (P.inside i X E))) atTop (𝓝 (P.mass i)) := by
  have ht : Tendsto (avg F h (fun _ => 1)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hne] with X hX
    exact (mean_const _ hX 1).symm
  let w := fun j => ind (j = i)
  have he (j X) (_ : 0 < X) (E) (_ : E ∈ sample F h X) (hj : P.inside j X E) :
      w j = ind (P.inside i X E) := by
    have hi : j = i ↔ P.inside i X E := ⟨fun h => h ▸ hj, fun h => P.unique hj h⟩
    simp [w,hi]
  have hm : P.expectation w = P.mass i := by
    unfold SampleCells.expectation
    rw [tsum_eq_single i (fun j hj => by simp [w,ind,hj])]
    simp [w,ind]
  simpa only [one_mul,mul_one,hm] using
    P.transfer (fun _ => zero_le_one) h1 ht w (fun j => ind_bounds _) _
      (fun _ _ _ => ind_bounds _) he

section Actual
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hBW : BarroeroWidmerInput) (hA : ClosedPointSupportBound K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hGood : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)

local notation "F₀" => rootFamily R
local notation "h₀" => actualFiniteCutoffs (fixedExtension_of_supportBound hA) hC (rootNegative R)

def CellsRawUpper (m : ℕ) : Prop :=
  ∀ G (i : CellIndex H G), RawUpper hC m (fun X E => ind (actualCellInside R H G i X E))

include hBW hA hR hP hred hI hf hGood hKT in
theorem relativeRank_of_shells (hq : RawUpper hC 5 (fun _ _ => 1))
    (h4 : ¬NumberField.IsTotallyReal K → CellsRawUpper R H 4)
    (h5 : NumberField.IsTotallyReal K → CellsRawUpper R H 5)
    (hKTall : KramerTunnellNonsquare R)
    (hK : KramerExtensionCorankParityInput (K:=K))
    (hGM : TotallyRealCorankParityInput R (actualFiveCorank (K:=K))) :
    RankWithoutShaGoal F₀ := by
  obtain ⟨hne,h1⟩ := actualCells_unweighted R H hBW (fixedExtension_of_supportBound hA) hR hP h₀
  have ht : Tendsto (weightAverage F₀ h₀ (fun _ _ => 1)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hne] with X hX
    exact (mean_const _ hX 1).symm
  have h5' (E : IsoClass K) : selmerSize F₀ 5 E - 6 = selmerIncrement F₀ 5 E - (5:ℕ) := by
    norm_num [selmerIncrement]
    ring
  have hu := fun {m : ℕ} => upperMoment hC hBW hA (localRootStability_conductor R hR) hP
    hred hI C hf (rootNegative R) (m:=m)
  refine relativeRank R H hBW hA hR hP hred hI C hf hGood hKT ?_ ?_ ?_ hKTall hK hGM
  · have hh := hu (m:=5) (by decide) (by decide) (fun _ _ => 1) (by norm_num) hq
      1 6 (selmerSize F₀ 5) ht h5'
    simp only [one_mul,mul_one] at hh
    exact hh
  · intro hn G i
    exact hu (m:=4) (by decide) (by decide) _ (fun _ _ => by unfold ind; split <;> norm_num)
      (h4 hn G i) _ 4 _ (cellLimit _ hne (h1 G) i) (fun _ => by norm_num [selmerIncrement])
  · intro ht' G i
    exact hu (m:=5) (by decide) (by decide) _ (fun _ _ => by unfold ind; split <;> norm_num)
      (h5 ht' G i) _ 6 _ (cellLimit _ hne (h1 G) i) h5'

end Actual

end SelmerRank.OneSidedRank
