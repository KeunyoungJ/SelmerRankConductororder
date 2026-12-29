import SelmerRank.TwistOrbits
import Mathlib.Topology.Algebra.InfiniteSum.Order

set_option autoImplicit false
noncomputable section
open Filter Asymptotics
open scoped Topology Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] (F : Family K)

def regularClass (E : IsoClass K) : Bool :=
  restrictedRegular (⊤ : Subgroup (SquareClasses K)) (restrictedOrbit ⊤ E)

def heightMoment (H : IsoClass K → ℝ) (s : ℝ) (E : IsoClass K) : ℝ :=
  if regularClass E then H E ^ (1/6 : ℝ) / (F.norm E : ℝ)^s else 0

def axisSet (X : ℝ) : Set (IsoClass K) :=
  {E | (F.norm E : ℝ) < X ∧ regularClass E = false}

theorem heightMoment_nonneg (H : IsoClass K → ℝ) (hH : ∀ E, 0 ≤ H E)
    (s : ℝ) (E : IsoClass K) : 0 ≤ heightMoment F H s E := by
  unfold heightMoment
  split
  · exact div_nonneg (Real.rpow_nonneg (hH E) _) (Real.rpow_nonneg (by positivity) _)
  · exact le_rfl

/-- The height moment and finite axis counts suffice for finiteness at every cutoff. -/
theorem finiteCutoffs_of_moment (H : IsoClass K → ℝ) (s : ℝ) (hs : 0 < s)
    (hH : ∀ E, 1 ≤ H E) (hN : ∀ E, 0 < F.norm E)
    (hMoment : Summable (heightMoment F H s)) (hAxes : ∀ X, (axisSet F X).Finite) :
    FiniteCutoffs F := by
  intro X
  by_cases hX : 0 < X
  · let a : ℝ := 1 / X^s
    have ha : 0 < a := by positivity
    have hsmall := hMoment.tendsto_cofinite_zero.eventually_lt_const ha
    have hf := eventually_cofinite.mp hsmall
    apply ((hAxes X).union hf).subset
    intro E hE
    by_cases he : regularClass E = true
    · right
      change ¬ heightMoment F H s E < a
      apply not_lt.mpr
      have hn : 0 < (F.norm E : ℝ) := by exact_mod_cast hN E
      have hp : (F.norm E : ℝ)^s ≤ X^s := Real.rpow_le_rpow hn.le hE.le hs.le
      have hh : 1 ≤ H E ^ (1/6 : ℝ) := Real.one_le_rpow (hH E) (by norm_num)
      simp only [heightMoment,he,ite_true,a]
      exact div_le_div₀ (by linarith) hh (Real.rpow_pos_of_pos hn _) hp
    · left
      exact ⟨hE, Bool.eq_false_of_not_eq_true he⟩
  · have hempty : {E : IsoClass K | (F.norm E : ℝ) < X} = ∅ := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact le_trans (le_of_not_gt hX) (by positivity)
    rw [hempty]
    exact Set.finite_empty

variable (h : FiniteCutoffs F)

def highSample (H : IsoClass K → ℝ) (X Z : ℝ) : Finset (IsoClass K) :=
  (sample F h X).filter fun E => regularClass E = true ∧ Z ≤ H E

/-- Weighted large-height tail before substituting the moving height cutoff. -/
theorem weighted_high_bound (H : IsoClass K → ℝ) (hH : ∀ E, 0 ≤ H E)
    (hN : ∀ E, 0 < F.norm E) {s ε C : ℝ} (hs : 0 ≤ s) (he : 0 ≤ ε) (hC : 0 ≤ C)
    (m : ℕ) (hm : ∀ E, selmerSize F m E ≤ C*(F.norm E : ℝ)^ε)
    (hMoment : Summable (heightMoment F H s)) {X Z : ℝ} (hX : 0 < X) (hZ : 0 < Z) :
    ∑ E ∈ highSample F h H X Z, selmerSize F m E ≤
      C * (∑' E, heightMoment F H s E) * X^(s+ε) / Z^(1/6 : ℝ) := by
  let A := C * X^(s+ε) / Z^(1/6 : ℝ)
  have hA : 0 ≤ A := by positivity
  have hterm (E : IsoClass K) (hE : E ∈ highSample F h H X Z) :
      selmerSize F m E ≤ A * heightMoment F H s E := by
    simp only [highSample, Finset.mem_filter,sample,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] at hE
    obtain ⟨hcut,hreg,hheight⟩ := hE
    have hn : 0 < (F.norm E : ℝ) := by exact_mod_cast hN E
    have hp := Real.rpow_le_rpow hn.le hcut.le hs
    have hp' := Real.rpow_le_rpow hn.le hcut.le he
    have hh := Real.rpow_le_rpow hZ.le hheight (by norm_num : (0 : ℝ) ≤ 1/6)
    have hratio : 1 ≤ (X^s/(F.norm E : ℝ)^s)*(H E^(1/6 : ℝ)/Z^(1/6 : ℝ)) :=
      one_le_mul_of_one_le_of_one_le
        ((one_le_div (Real.rpow_pos_of_pos hn _)).2 hp)
        ((one_le_div (Real.rpow_pos_of_pos hZ _)).2 hh)
    calc
      _ ≤ C*(F.norm E : ℝ)^ε := hm E
      _ ≤ C*X^ε := mul_le_mul_of_nonneg_left hp' hC
      _ ≤ C*X^ε*((X^s/(F.norm E : ℝ)^s)*(H E^(1/6 : ℝ)/Z^(1/6 : ℝ))) :=
        le_mul_of_one_le_right (by positivity) hratio
      _ = _ := by
        simp only [A, heightMoment,hreg,ite_true,Real.rpow_add hX]
        ring
  calc
    _ ≤ ∑ E ∈ highSample F h H X Z, A * heightMoment F H s E := Finset.sum_le_sum hterm
    _ = A * ∑ E ∈ highSample F h H X Z, heightMoment F H s E := by rw [Finset.mul_sum]
    _ ≤ A * ∑' E, heightMoment F H s E :=
      mul_le_mul_of_nonneg_left (hMoment.sum_le_tsum _ (fun E _ => heightMoment_nonneg F H hH s E)) hA
    _ = _ := by dsimp [A]; ring

/-- Selmer averages: the exponent at Z = X^(1+γ) is 5/6-γ/6+2ε. -/
theorem weighted_high_isBigO (H : IsoClass K → ℝ) (hH : ∀ E, 0 ≤ H E)
    (hN : ∀ E, 0 < F.norm E) {γ ε C : ℝ} (he : 0 ≤ ε) (hC : 0 ≤ C)
    (m : ℕ) (hm : ∀ E, selmerSize F m E ≤ C*(F.norm E : ℝ)^ε)
    (hMoment : Summable (heightMoment F H (1+ε))) :
    (fun X => ∑ E ∈ highSample F h H X (X^(1+γ)), selmerSize F m E) =O[atTop]
      fun X : ℝ => X^(5/6-γ/6+2*ε) := by
  refine isBigO_iff.mpr ⟨C * ∑' E, heightMoment F H (1+ε) E, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  have hbound := weighted_high_bound F h H hH hN (by linarith : 0 ≤ 1+ε) he hC m hm hMoment
    hX (Real.rpow_pos_of_pos hX (1+γ))
  have heq : X^(1+ε+ε)/(X^(1+γ))^(1/6 : ℝ) = X^(5/6-γ/6+2*ε) := by
    rw [← Real.rpow_mul hX.le,← Real.rpow_sub hX]
    congr 1
    ring
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  rw [mul_div_assoc, heq] at hbound
  exact hbound

section CountTransfer

variable (H : IsoClass K → ℝ)

def axisSample (X : ℝ) : Finset (IsoClass K) :=
  (sample F h X).filter fun E => regularClass E = false

def centralSample (X Z : ℝ) : Finset (IsoClass K) :=
  (sample F h X).filter fun E => regularClass E = true ∧ H E < Z

theorem sum_split_height (w : IsoClass K → ℝ) (X Z : ℝ) :
    ∑ E ∈ sample F h X, w E =
      (∑ E ∈ centralSample F h H X Z, w E) +
      (∑ E ∈ highSample F h H X Z, w E) +
      ∑ E ∈ axisSample F h X, w E := by
  have h₁ := Finset.sum_filter_add_sum_filter_not (sample F h X)
    (fun E => regularClass E = true) w
  have h₂ := Finset.sum_filter_add_sum_filter_not
    ((sample F h X).filter (fun E => regularClass E = true)) (fun E => H E < Z) w
  rw [Finset.filter_filter,Finset.filter_filter] at h₂
  have hnot : ((sample F h X).filter fun E => ¬regularClass E = true) = axisSample F h X := by
    ext E
    cases regularClass E <;> simp [axisSample]
  rw [hnot] at h₁
  have hcen : centralSample F h H X Z =
      (sample F h X).filter (fun E => regularClass E = true ∧ H E < Z) := by
    ext E
    rfl
  have hhigh : highSample F h H X Z =
      (sample F h X).filter (fun E => regularClass E = true ∧ ¬H E < Z) := by
    ext E
    simp [highSample,not_lt]
  rw [hcen,hhigh,h₂,h₁]

/-- The exceptional classes carry the same individual Selmer bound. -/
theorem weighted_axes_isBigO {ε C : ℝ} (he : 0 ≤ ε) (hC : 0 ≤ C)
    (m : ℕ) (hm : ∀ E, selmerSize F m E ≤ C*(F.norm E : ℝ)^ε)
    (hAxes : (fun X => ((axisSample F h X).card : ℝ)) =O[atTop]
      fun X : ℝ => X^(1/2+ε)) :
    (fun X => ∑ E ∈ axisSample F h X, selmerSize F m E) =O[atTop]
      fun X : ℝ => X^(1/2+2*ε) := by
  have hb : (fun X => ∑ E ∈ axisSample F h X, selmerSize F m E) =O[atTop]
      fun X : ℝ => ((axisSample F h X).card : ℝ)*X^ε := by
    refine isBigO_iff.mpr ⟨C,?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ∑ _E ∈ axisSample F h X, C*X^ε := by
        apply Finset.sum_le_sum
        intro E hE
        have hcut : (F.norm E : ℝ) < X := by
          simp only [axisSample,Finset.mem_filter,sample,Set.Finite.mem_toFinset,
            Set.mem_ofPred_eq] at hE
          exact hE.1
        exact (hm E).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hcut.le he) hC)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring
  refine hb.trans ((hAxes.mul (isBigO_refl (fun X : ℝ => X^ε) atTop)).congr' EventuallyEq.rfl ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  rw [← Real.rpow_add hX]
  congr 1
  ring

theorem power_isBigO {a b : ℝ} (hab : a ≤ b) :
    (fun X : ℝ => X^a) =O[atTop] fun X : ℝ => X^b := by
  refine isBigO_iff.mpr ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  have hX0 : 0 ≤ X := by linarith
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg hX0 _),one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hX hab

/-- The central count, large-height tail and exceptional tail give an estimate
on the full conductor sample with a common power saving for this weight. -/
theorem full_count_of_central {γ ε c δ C a : ℝ}
    (hH : ∀ E, 0 ≤ H E) (hN : ∀ E, 0 < F.norm E)
    (he : 0 ≤ ε) (hC : 0 ≤ C)
    (hγ : 0 < γ) (hε : ε < γ/24) (hγ' : γ < 1/4)
    (hδ : 0 < δ)
    (m : ℕ) (hm : ∀ E, selmerSize F m E ≤ C*(F.norm E : ℝ)^ε)
    (hMoment : Summable (heightMoment F H (1+ε)))
    (hAxes : (fun X => ((axisSample F h X).card : ℝ)) =O[atTop] fun X : ℝ => X^(1/2+ε))
    (hcentral : CountEstimate (fun X => ∑ E ∈ centralSample F h H X (X^(1+γ)),
      selmerSize F m E) c δ a) :
    CountEstimate (selmerSum F h m) c (min δ (min (γ/6-2*ε) (1/3-2*ε))) a ∧
      0 < min δ (min (γ/6-2*ε) (1/3-2*ε)) := by
  let d := min δ (min (γ/6-2*ε) (1/3-2*ε))
  have hd : 0 < d := by
    dsimp [d]
    apply lt_min hδ
    apply lt_min <;> linarith
  refine ⟨?_,hd⟩
  have h₁ : δ ≥ d := min_le_left _ _
  have h₂ : γ/6-2*ε ≥ d := le_trans (min_le_right _ _) (min_le_left _ _)
  have h₃ : 1/3-2*ε ≥ d := le_trans (min_le_right _ _) (min_le_right _ _)
  have hcen := hcentral.trans (power_isBigO (show 5/6-δ ≤ 5/6-d by linarith))
  have hhigh := (weighted_high_isBigO F h H hH hN he hC m hm hMoment).trans
    (power_isBigO (show 5/6-γ/6+2*ε ≤ 5/6-d by linarith))
  have haxis := (weighted_axes_isBigO F h he hC m hm hAxes).trans
    (power_isBigO (show 1/2+2*ε ≤ 5/6-d by linarith))
  unfold CountEstimate
  apply ((hcen.add hhigh).add haxis).congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun X => by
    change (∑ E ∈ centralSample F h H X (X^(1+γ)), selmerSize F m E) -
      a * (c * X^(5/6 : ℝ)) +
      (∑ E ∈ highSample F h H X (X^(1+γ)), selmerSize F m E) +
      (∑ E ∈ axisSample F h X, selmerSize F m E) =
      (∑ E ∈ sample F h X, selmerSize F m E) - a * (c * X^(5/6 : ℝ))
    rw [sum_split_height F h H (selmerSize F m) X (X^(1+γ))]
    ring

def meanCoefficient (m : ℕ) : ℝ :=
  match m with
  | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 7 | 5 => 6 | _ => 0

/-- Once the central weighted counts, the height moment and the individual
Selmer bound are available, no further high-height hypothesis is needed. -/
theorem meanGoal_of_central {γ ε c δ C : ℝ}
    (hH : ∀ E, 0 ≤ H E) (hN : ∀ E, 0 < F.norm E)
    (he : 0 ≤ ε) (hC : 0 ≤ C) (hc : 0 < c)
    (hγ : 0 < γ) (hε : ε < γ/24) (hγ' : γ < 1/4) (hδ : 0 < δ)
    (hf : ∀ m : ℕ, 2 ≤ m → m ≤ 5 → ∀ E, Finite (F.selmer m E))
    (hS1 : ∀ E, selmerSize F 1 E = 1)
    (hm : ∀ m : ℕ, 1 ≤ m → m ≤ 5 → ∀ E, selmerSize F m E ≤ C*(F.norm E : ℝ)^ε)
    (hMoment : Summable (heightMoment F H (1+ε)))
    (hAxes : (fun X => ((axisSample F h X).card : ℝ)) =O[atTop] fun X : ℝ => X^(1/2+ε))
    (hcentral : ∀ m : ℕ, 1 ≤ m → m ≤ 5 →
      CountEstimate (fun X => ∑ E ∈ centralSample F h H X (X^(1+γ)), selmerSize F m E)
        c δ (meanCoefficient m)) : MeanGoal F := by
  let d := min δ (min (γ/6-2*ε) (1/3-2*ε))
  have hd : ∀ m : ℕ, 1 ≤ m → m ≤ 5 → CountEstimate (selmerSum F h m) c d (meanCoefficient m) ∧
      0 < d := fun m hm₁ hm₅ => full_count_of_central F h H hH hN he hC hγ hε hγ' hδ m
        (hm m hm₁ hm₅) hMoment hAxes (hcentral m hm₁ hm₅)
  have hsum : selmerSum F h 1 = fun X => ((sample F h X).card : ℝ) := by
    funext X
    change ∑ E ∈ sample F h X, selmerSize F 1 E = _
    simp [hS1]
  have hd1 := (hd 1 (by decide) (by decide)).1
  rw [hsum] at hd1
  exact meanGoal_of_counts F h hf hc (hd 1 (by decide) (by decide)).2
    hd1 (hd 2 (by decide) (by decide)).1 (hd 3 (by decide) (by decide)).1
    (hd 4 (by decide) (by decide)).1 (hd 5 (by decide) (by decide)).1

end CountTransfer

end SelmerRank
