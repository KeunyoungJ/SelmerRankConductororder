import SelmerRank.ActualCellSubcount
import SelmerRank.ActualMatchingPositive

set_option autoImplicit false
noncomputable section
open NumberField Filter
open scoped NumberField Classical Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def actualCellCount {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (h : FiniteCutoffs (rootFamily R)) (X : ℝ) : ℝ :=
  ∑ E ∈ sample (rootFamily R) h X, ind (actualCellInside R H Γ i X E)

theorem actualCellCount_class_sum {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (h : FiniteCutoffs (rootFamily R)) (X : ℝ) :
    actualCellCount R H Γ i h X = ∑ c : ClassGroup (𝓞 K), ((actualClassCellSample R H Γ i h c X).card:ℝ) := by
  let T := (sample (rootFamily R) h X).filter fun E => actualCellInside R H Γ i X E
  have he : actualCellCount R H Γ i h X = (T.card:ℝ) := by
    unfold actualCellCount T ind
    rw [Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro E _
    split_ifs <;> norm_num
  rw [he,Finset.card_eq_sum_card_fiberwise (s:=T) (t:=Finset.univ) (f:=classContent) (fun _ _ => Finset.mem_univ _),Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro c _
  congr 2
  ext E
  simp [T,actualClassCellSample,and_assoc]

theorem actualCellCount_lower {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (h : FiniteCutoffs (rootFamily R)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, centralCountConstant hC*(actualTwistCells R H hR Γ).mass i - ε ≤
      actualCellCount R H Γ i h X/X^(5/6:ℝ) := by
  let n := (NumberField.classNumber K:ℝ)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast NumberField.classNumber_pos K
  have h := fun c : ClassGroup (𝓞 K) => actualClassCell_lower R H hR Γ i hBW hA h c (ε/n) (div_pos hε hn)
  filter_upwards [eventually_all.mpr h] with X hX
  rw [actualCellCount_class_sum,Finset.sum_div]
  have hb := Finset.sum_le_sum (s := (Finset.univ : Finset (ClassGroup (𝓞 K)))) (fun c _ => hX c)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hb
  change n*(2/(Units.torsionOrder K:ℝ)*rawCentralConstant hC*(actualTwistCells R H hR Γ).mass i-ε/n) ≤ _ at hb
  have he : n*(2/(Units.torsionOrder K:ℝ)*rawCentralConstant hC*(actualTwistCells R H hR Γ).mass i-ε/n) =
      centralCountConstant hC*(actualTwistCells R H hR Γ).mass i-ε := by
    unfold centralCountConstant
    field_simp [hn.ne',show (Units.torsionOrder K:ℝ) ≠ 0 by unfold Units.torsionOrder; exact_mod_cast Nat.card_pos.ne']
    dsimp [n]
    ring
  rwa [he] at hb

theorem actualCell_subcounts {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (hR : LocalRootStability R) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (h : FiniteCutoffs (rootFamily R)) :
    ∃ A : ℝ → ℝ, Tendsto (fun X => A X/(centralCountConstant hC*X^(5/6:ℝ))) atTop
      (𝓝 ((actualTwistCells R H hR Γ).mass i)) ∧
      ∀ᶠ X in atTop, A X ≤ ∑ E ∈ sample (rootFamily R) h X, ind ((actualTwistCells R H hR Γ).inside i X E) := by
  let c := centralCountConstant hC
  let p := (actualTwistCells R H hR Γ).mass i
  let N := actualCellCount R H Γ i h
  have hc : 0 < c := centralCountConstant_positive hC (localRootStability_conductor R hR)
  let A : ℝ → ℝ := fun X => min (c*X^(5/6:ℝ)*p) (N X)
  refine ⟨A,?_,Eventually.of_forall (fun X => min_le_right _ _)⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hε : 0 < (p-a)*c/2 := by positivity
    filter_upwards [eventually_gt_atTop (0:ℝ),actualCellCount_lower R H hR Γ i hBW hA h _ hε] with X hX hbound
    have hP := Real.rpow_pos_of_pos hX (5/6:ℝ)
    have hcp := mul_pos hc hP
    change a < min (c*X^(5/6:ℝ)*p) (N X)/(c*X^(5/6:ℝ))
    rw [lt_div_iff₀ hcp,lt_min_iff]
    refine ⟨by nlinarith [mul_lt_mul_of_pos_left ha hcp],?_⟩
    have hh : c*a < N X/X^(5/6:ℝ) := by
      change c*p-(p-a)*c/2 ≤ N X/X^(5/6:ℝ) at hbound
      nlinarith [mul_pos (sub_pos.mpr ha) hc]
    have hh' := (lt_div_iff₀ hP).mp hh
    linarith
  · intro b hb
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    have hcp := mul_pos hc (Real.rpow_pos_of_pos hX (5/6:ℝ))
    change min (c*X^(5/6:ℝ)*p) (N X)/(c*X^(5/6:ℝ)) < b
    rw [div_lt_iff₀ hcp]
    exact (min_le_left _ _).trans_lt (by nlinarith [mul_lt_mul_of_pos_left hb hcp])

theorem actualMatching_limit_positive (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hG : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R)
    (h : FiniteCutoffs (rootFamily R)) :
    Tendsto (matched (rootFamily R) h) atTop
      (𝓝 (sSup (Set.range fun G => (actualTwistCells R H hR G).κ))) ∧
      0 < sSup (Set.range fun G => (actualTwistCells R H hR G).κ) := by
  let hSt := localRootStability_conductor R hR
  let γ := sieveEta K/16
  have hγ : 0 < γ := div_pos sieveEta_pos (by norm_num)
  have hδ : 0 < γ/24 := div_pos hγ (by norm_num)
  have hc := centralCountConstant_positive hC hSt
  apply actualMatching_of_central_subcounts hA (fun G => actualTwistCells R H hR G) h hc hδ hγ
    (sieveGamma_lt_quarter (le_refl (sieveEta K/16)))
  · have hh := actualCentralCountEstimate hBW hA hC hSt hP (rootNegative R) h hγ (le_refl _)
    have he : centralMass (rootFamily R) h γ (fun _ => 1) = fun X =>
        ((centralSample (rootFamily R) h correctedHeight X (X^(1+γ))).card:ℝ) := by
      funext X
      simp [centralMass]
    rw [he]
    exact hh
  · exact fun G i => actualCell_subcounts R H hR G i hBW hA h
  · exact actualTwistCells_positive_witness R H hR hG hKT

theorem actualMatching_limit_of_fixedExtension (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) (H : HilbertInput K)
    (hR : LocalRootStability R) (hP : PotentiallyMultiplicativeInput hC)
    (hG : GoodRamifiedReductionInput K) (hKT : KramerTunnellGoodInput R) :
    Tendsto (matched (rootFamily R) (actualFiniteCutoffs hA hC (rootNegative R))) atTop
      (𝓝 (sSup (Set.range fun G => (actualTwistCells R H hR G).κ))) ∧
      0 < sSup (Set.range fun G => (actualTwistCells R H hR G).κ) :=
  actualMatching_limit_positive hBW hA R H hR hP hG hKT (actualFiniteCutoffs hA hC (rootNegative R))

theorem actualDenominator_of_fixedExtension (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool) :
    ∃ δ : ℝ, 0 < δ ∧ CountEstimate
      (fun X => ((sample ((actualConductorData hC).family negative) (actualFiniteCutoffs hA hC negative) X).card:ℝ))
      (centralCountConstant hC) δ 1 :=
  actualUnweightedDenominator hBW hA hC hS hP negative (actualFiniteCutoffs hA hC negative)

end SelmerRank
