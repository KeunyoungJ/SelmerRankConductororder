import SelmerRank.Matching

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] (F : Family K) (h : FiniteCutoffs F)

abbrev selmerSize (m : ℕ) (E : IsoClass K) : ℝ := Nat.card (F.selmer m E)

def weightAverage (f : ℝ → IsoClass K → ℝ) (X : ℝ) : ℝ :=
  mean (sample F h X) (f X)

def weightedSelmer (W : ℝ → IsoClass K → ℝ) (m : ℕ) : ℝ → ℝ :=
  weightAverage F h fun X E => W X E * selmerSize F m E

def weightedDifference (W : ℝ → IsoClass K → ℝ) : ℝ → ℝ :=
  weightAverage F h fun X E => W X E * (selmerSize F 4 E-selmerSize F 2 E)

def selmerAverage (m : ℕ) : ℝ → ℝ := avg F h (selmerSize F m)

theorem weightedDifference_limit (W : ℝ → IsoClass K → ℝ) (κ : ℝ)
    (h2 : Tendsto (weightedSelmer F h W 2) atTop (𝓝 (3*κ)))
    (h4 : Tendsto (weightedSelmer F h W 4) atTop (𝓝 (7*κ))) :
    Tendsto (weightedDifference F h W) atTop (𝓝 (4*κ)) := by
  have ht := h4.sub h2
  convert ht using 1
  · funext X
    unfold weightedDifference weightedSelmer weightAverage
    rw [← mean_sub]
    congr 1
    funext E
    ring
  · ring_nf

theorem rankAvg_nonneg (X : ℝ) : 0 ≤ rankAvg F h X := by
  unfold rankAvg avg
  positivity

theorem rankAvg_bounded_below : IsBoundedUnder (· ≥ ·) atTop (rankAvg F h) := by
  refine ⟨0, ?_⟩
  change ∀ᶠ X in atTop, 0 ≤ rankAvg F h X
  exact Eventually.of_forall (rankAvg_nonneg F h)

theorem prob_le_one (P : ℕ → Prop) (X : ℝ) : prob F h P X ≤ 1 := by
  by_cases hn : (sample F h X).Nonempty
  · change mean (sample F h X) (fun E => ind (P (F.rank E))) ≤ 1
    rw [← mean_const (sample F h X) hn (1 : ℝ)]
    exact mean_mono _ fun E _ => (ind_bounds (P (F.rank E))).2
  · have hempty : sample F h X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [prob, avg, hempty]

theorem prob_bounded_above (P : ℕ → Prop) : IsBoundedUnder (· ≤ ·) atTop (prob F h P) := by
  refine ⟨1, ?_⟩
  change ∀ᶠ X in atTop, prob F h P X ≤ 1
  exact Eventually.of_forall (prob_le_one F h P)

theorem rankAvg_bounded (hq : Tendsto (selmerAverage F h 5) atTop (𝓝 6))
    (hs : ∀ E, (5 : ℝ)^(F.rank E) ≤ selmerSize F 5 E)
    (hne : Populated F h) : IsBoundedUnder (· ≤ ·) atTop (rankAvg F h) := by
  refine ⟨2, ?_⟩
  change ∀ᶠ X in atTop, rankAvg F h X ≤ 2
  filter_upwards [hq.eventually_lt_const (show (6 : ℝ) < 7 by norm_num), hne] with X hqX hn
  have hh := mean_mono (sample F h X) (f := fun E => (F.rank E : ℝ))
    (g := fun E => (selmerSize F 5 E+15)/20) (fun E _ =>
      by have hb := (fiveBounds (F.rank E) (selmerSize F 5 E) (hs E)).2.2.1; linarith)
  simp only [mean_div, mean_add, mean_const _ hn] at hh
  change rankAvg F h X ≤ (selmerAverage F h 5 X+15)/20 at hh
  linarith

private theorem upper_limit {u v : ℝ → ℝ} {a : ℝ}
    (hu : IsBoundedUnder (· ≥ ·) atTop u)
    (hv : Tendsto v atTop (𝓝 a)) (h : ∀ᶠ X in atTop, u X ≤ v X) :
    limsup u atTop ≤ a := by
  rw [← hv.limsup_eq]
  exact limsup_le_limsup h hu.isCoboundedUnder_le hv.isBoundedUnder_le

private theorem lower_limit {u v : ℝ → ℝ} {a : ℝ}
    (hu : IsBoundedUnder (· ≤ ·) atTop u)
    (hv : Tendsto v atTop (𝓝 a)) (h : ∀ᶠ X in atTop, v X ≤ u X) :
    a ≤ liminf u atTop := by
  rw [← hv.liminf_eq]
  exact liminf_le_liminf h hv.isBoundedUnder_ge hu.isCoboundedUnder_ge

section Weighted
variable (W : ℝ → IsoClass K → ℝ) (κ : ℝ)
variable (hne : Populated F h)
variable (hw : ∀ X E, E ∈ sample F h X → 0 ≤ W X E ∧ W X E ≤ 1)
variable (hb : Tendsto (weightAverage F h W) atTop (𝓝 κ))
variable (hq : Tendsto (selmerAverage F h 5) atTop (𝓝 6))
variable (ht : Tendsto (weightedSelmer F h W 5) atTop (𝓝 (6*κ)))
variable (hd : Tendsto (weightedDifference F h W) atTop (𝓝 (4*κ)))

include hne hw hb hq ht in
theorem fiveLimits (n : IsoClass K → ℕ)
    (hr : ∀ E, F.rank E ≤ n E)
    (hs : ∀ E, (5 : ℝ)^(n E) ≤ selmerSize F 5 E)
    (hp : ∀ᶠ X in atTop, mean (sample F h X) (fun E => W X E * parity (n E)) =
      weightAverage F h W X / 2) :
    limsup (rankAvg F h) atTop ≤ 21/20-3/10*κ ∧
      3/8*κ ≤ liminf (prob F h (· = 0)) atTop := by
  have hupper := (((hq.sub ht).add ((hb.const_sub 1).const_mul 15)).div_const 20).add
    (hb.div_const 2) |>.add ((ht.sub (hb.const_mul 3)).div_const 12)
  have hlower := (hb.div_const 2).sub ((ht.sub (hb.const_mul 3)).div_const 24)
  have hupper' : Tendsto (fun X =>
      (selmerAverage F h 5 X-weightedSelmer F h W 5 X+15*(1-weightAverage F h W X))/20+
      weightAverage F h W X/2+(weightedSelmer F h W 5 X-3*weightAverage F h W X)/12)
      atTop (𝓝 (21/20-3/10*κ)) := by convert hupper using 1; ring
  have hlower' : Tendsto (fun X => weightAverage F h W X/2-
      (weightedSelmer F h W 5 X-3*weightAverage F h W X)/24) atTop (𝓝 (3/8*κ)) := by
    convert hlower using 1
    ring
  constructor
  · apply upper_limit (rankAvg_bounded_below F h) hupper'
    filter_upwards [hne,hp] with X hX hP
    exact (finiteFiveRankZero (S := sample F h X) F.rank n (selmerSize F 5) (W X)
      hX (hw X) hP (fun E _ => hr E) (fun E _ => hs E)).1
  · apply lower_limit (prob_bounded_above F h (· = 0)) hlower'
    filter_upwards [hne,hp] with X hX hP
    exact (finiteFiveRankZero (S := sample F h X) F.rank n (selmerSize F 5) (W X)
      hX (hw X) hP (fun E _ => hr E) (fun E _ => hs E)).2

include hne hw hb hq ht in
theorem absoluteLimits
    (hs : ∀ E, (5 : ℝ)^(F.rank E) ≤ selmerSize F 5 E)
    (hp : ∀ᶠ X in atTop, mean (sample F h X) (fun E => W X E * parity (F.rank E)) =
      weightAverage F h W X / 2) : AbsoluteBounds F h κ := by
  obtain ⟨hR,hZ⟩ := fiveLimits F h W κ hne hw hb hq ht F.rank (fun _ => le_rfl) hs hp
  refine ⟨hR,?_,hZ,?_⟩
  · have hl := (((hq.sub_const 1).sub (hb.const_mul 2)).div_const 24).const_sub 1
    have hl' : Tendsto (fun X => 1-(selmerAverage F h 5 X-1-2*weightAverage F h W X)/24)
        atTop (𝓝 (19/24+κ/12)) := by convert hl using 1; ring
    apply lower_limit (prob_bounded_above F h (· ≤ 1)) hl'
    filter_upwards [hne,hp] with X hX hP
    exact (finiteRankDensities (S := sample F h X) F.rank F.rank (selmerSize F 5) (W X)
      hX (hw X) hP rfl (fun E _ => hs E)).1
  · have hl := (hb.div_const 2).sub ((ht.sub (hb.const_mul 3)).div_const 120)
    have hl' : Tendsto (fun X => weightAverage F h W X/2-
        (weightedSelmer F h W 5 X-3*weightAverage F h W X)/120)
        atTop (𝓝 (19/40*κ)) := by convert hl using 1; ring
    apply lower_limit (prob_bounded_above F h (· = 1)) hl'
    filter_upwards [hne,hp] with X hX hP
    exact (finiteRankDensities (S := sample F h X) F.rank F.rank (selmerSize F 5) (W X)
      hX (hw X) hP rfl (fun E _ => hs E)).2

include hne hw hb hq hd in
theorem mixedLimits (n : IsoClass K → ℕ)
    (hr : ∀ E, F.rank E ≤ n E)
    (hs : ∀ E, (5 : ℝ)^(F.rank E) ≤ selmerSize F 5 E)
    (hD : ∀ E, (4 : ℝ)^(n E)-2^(n E) ≤ selmerSize F 4 E-selmerSize F 2 E)
    (hp : ∀ᶠ X in atTop, mean (sample F h X) (fun E => W X E * parity (n E)) =
      weightAverage F h W X / 2) :
    limsup (rankAvg F h) atTop ≤ 21/20-κ/5 ∧
      κ/4 ≤ liminf (prob F h (· = 0)) atTop := by
  have hu := ((hq.add_const 15).div_const 20).add ((hd.sub (hb.const_mul 7)).div_const 15)
  have hl := (hb.div_const 2).sub ((hd.sub hb).div_const 12)
  have hu' : Tendsto (fun X => (selmerAverage F h 5 X+15)/20+
      (weightedDifference F h W X-7*weightAverage F h W X)/15)
      atTop (𝓝 (21/20-κ/5)) := by convert hu using 1; ring
  have hl' : Tendsto (fun X => weightAverage F h W X/2-
      (weightedDifference F h W X-weightAverage F h W X)/12)
      atTop (𝓝 (κ/4)) := by convert hl using 1; ring
  constructor
  · apply upper_limit (rankAvg_bounded_below F h) hu'
    filter_upwards [hne,hp] with X hX hP
    exact (finiteMixedRankZero (S := sample F h X) F.rank n (selmerSize F 5)
      (fun E => selmerSize F 4 E-selmerSize F 2 E) (W X)
      hX (hw X) hP (fun E _ => hr E) (fun E _ => hs E) (fun E _ => hD E)).1
  · apply lower_limit (prob_bounded_above F h (· = 0)) hl'
    filter_upwards [hne,hp] with X hX hP
    exact (finiteMixedRankZero (S := sample F h X) F.rank n (selmerSize F 5)
      (fun E => selmerSize F 4 E-selmerSize F 2 E) (W X)
      hX (hw X) hP (fun E _ => hr E) (fun E _ => hs E) (fun E _ => hD E)).2

end Weighted

end SelmerRank
