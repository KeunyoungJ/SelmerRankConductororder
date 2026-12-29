import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
Selmer averages and rank bounds for isomorphism classes ordered by conductor.
The common estimates use `Family`. The manuscript theorems instantiate it
with the arithmetic data in `OrbitConductor` and `SelmerRankManuscript`.
-/

set_option autoImplicit false

noncomputable section
open Filter Asymptotics
open scoped Topology

namespace SelmerRank

variable {K : Type} [Field K]

abbrev Pair (K : Type) [Field K] :=
  {p : K × K // 4 * p.1 ^ 3 + 27 * p.2 ^ 2 ≠ 0}

/-- w = 2 gives short-equation isomorphism, w = 1 gives quadratic twist orbits. -/
def scale (K : Type) [Field K] (w : ℕ) : Setoid (Pair K) where
  r p q := ∃ u : Kˣ, q.val.1 = (u : K) ^ (w * 2) * p.val.1 ∧
    q.val.2 = (u : K) ^ (w * 3) * p.val.2
  iseqv := by
    constructor
    · intro p
      exact ⟨1, by simp, by simp⟩
    · rintro p q ⟨u, h, k⟩
      refine ⟨u⁻¹, ?_, ?_⟩
      · rw [h, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
      · rw [k, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
    · rintro p q r ⟨u, h, k⟩ ⟨v, a, b⟩
      refine ⟨v * u, ?_, ?_⟩
      · rw [a, h, Units.val_mul, mul_pow, mul_assoc]
      · rw [b, k, Units.val_mul, mul_pow, mul_assoc]

abbrev IsoClass (K : Type) [Field K] := Quotient (scale K 2)
abbrev Orbit (K : Type) [Field K] := Quotient (scale K 1)

def orbit : IsoClass K → Orbit K :=
  Quotient.map id (by
    rintro p q ⟨u, h, k⟩
    exact ⟨u ^ 2, by simpa [← pow_mul] using h, by simpa [← pow_mul] using k⟩)

variable [NumberField K]

/-- Data on isomorphism classes. The means use the conductor norm and
Selmer groups. The rank bounds also use Mordell–Weil rank and the sign. -/
structure Family (K : Type) [Field K] [NumberField K] where
  norm : IsoClass K → ℕ
  selmer : ℕ → IsoClass K → Type
  rank : IsoClass K → ℕ
  negative : IsoClass K → Bool

variable (F : Family K)

def FiniteCutoffs : Prop := ∀ X : ℝ, {E | (F.norm E : ℝ) < X}.Finite

def sample (h : FiniteCutoffs F) (X : ℝ) : Finset (IsoClass K) := (h X).toFinset

def Populated (h : FiniteCutoffs F) : Prop :=
  ∀ᶠ X in atTop, (sample F h X).Nonempty

def avg (h : FiniteCutoffs F) (f : IsoClass K → ℝ) (X : ℝ) : ℝ :=
  (∑ E ∈ sample F h X, f E) / (sample F h X).card

def ErrorAt (h : FiniteCutoffs F) (δ : ℝ) (m : ℕ) (c : ℝ) : Prop :=
  (fun X => avg F h (fun E => (Nat.card (F.selmer m E) : ℝ)) X - c) =O[atTop]
    fun X : ℝ => X ^ (-δ)

/-- Selmer averages by conductor. Finiteness prevents Nat.card's infinite default. -/
def MeanGoal : Prop :=
  ∃ h : FiniteCutoffs F, Populated F h ∧
    (∀ m : ℕ, 2 ≤ m → m ≤ 5 → ∀ E, Finite (F.selmer m E)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ErrorAt F h δ 2 3 ∧ ErrorAt F h δ 3 4 ∧
      ErrorAt F h δ 4 7 ∧ ErrorAt F h δ 5 6

/-- A count on the full conductor sample, after the weighted height tail. -/
def CountEstimate (A : ℝ → ℝ) (c δ s : ℝ) : Prop :=
  (fun X => A X - s * (c * X ^ (5 / 6 : ℝ))) =O[atTop]
    fun X : ℝ => X ^ (5 / 6 - δ)

theorem denominator_equiv {D : ℝ → ℝ} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hd : CountEstimate D c δ 1) :
    D ~[atTop] (fun X => c * X ^ (5 / 6 : ℝ)) := by
  have hpow : (fun X : ℝ => X ^ (5 / 6 - δ)) =o[atTop]
      (fun X => X ^ (5 / 6 : ℝ)) := by
    apply isLittleO_of_tendsto'
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX hz
      exact ((Real.rpow_pos_of_pos hX _).ne' hz).elim
    · refine (tendsto_rpow_neg_atTop hδ).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      rw [← Real.rpow_sub hX, sub_right_comm, sub_self, zero_sub]
  simp only [CountEstimate, one_mul] at hd
  exact (hd.trans_isLittleO hpow).const_mul_right hc.ne'

/-- Division preserves the common exponent. Only eventual positivity is used. -/
theorem ratio_error {A D : ℝ → ℝ} {c δ s : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hd : CountEstimate D c δ 1) (ha : CountEstimate A c δ s) :
    (fun X => A X / D X - s) =O[atTop] fun X : ℝ => X ^ (-δ) := by
  have eqv := denominator_equiv hc hδ hd
  have hp := eqv.eventually_pos ((eventually_gt_atTop (0 : ℝ)).mono
    fun X hX => mul_pos hc (Real.rpow_pos_of_pos hX _))
  simp only [CountEstimate, one_mul] at hd
  unfold CountEstimate at ha
  apply IsBigO.of_const_mul_right (c := c⁻¹)
  refine ((ha.sub (hd.const_mul_left s)).mul eqv.inv.isBigO).congr' ?_ ?_
  · filter_upwards [hp] with X hX
    simp only [Pi.inv_apply]
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    simp only [Pi.inv_apply, Real.rpow_sub hX, Real.rpow_neg hX.le]
    have hpow := Real.rpow_pos_of_pos hX (5 / 6)
    have hdelta := Real.rpow_pos_of_pos hX δ
    field_simp

def selmerSum (h : FiniteCutoffs F) (m : ℕ) (X : ℝ) : ℝ :=
  ∑ E ∈ sample F h X, (Nat.card (F.selmer m E) : ℝ)

theorem meanGoal_of_counts (h : FiniteCutoffs F)
    (hf : ∀ m : ℕ, 2 ≤ m → m ≤ 5 → ∀ E, Finite (F.selmer m E))
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hd : CountEstimate (fun X => ((sample F h X).card : ℝ)) c δ 1)
    (h₂ : CountEstimate (selmerSum F h 2) c δ 3)
    (h₃ : CountEstimate (selmerSum F h 3) c δ 4)
    (h₄ : CountEstimate (selmerSum F h 4) c δ 7)
    (h₅ : CountEstimate (selmerSum F h 5) c δ 6) : MeanGoal F := by
  refine ⟨h, ?_, hf, δ, hδ, ratio_error hc hδ hd h₂, ratio_error hc hδ hd h₃,
    ratio_error hc hδ hd h₄, ratio_error hc hδ hd h₅⟩
  have hp := (denominator_equiv hc hδ hd).eventually_pos
    ((eventually_gt_atTop (0 : ℝ)).mono fun X hX => mul_pos hc (Real.rpow_pos_of_pos hX _))
  exact hp.mono fun X hX => Finset.card_pos.mp (by exact_mod_cast hX)

/-- Full orbits include both axes. The finite-subgroup weights may omit them. -/
def matched (h : FiniteCutoffs F) (X : ℝ) : ℝ := by
  classical
  let s := sample F h X
  let n (j : Orbit K) (b : Bool) :=
    (s.filter fun E => orbit E = j ∧ F.negative E = b).card
  exact ((∑ j ∈ s.image orbit, 2 * min (n j false) (n j true) : ℕ) : ℝ) / s.card

def rankAvg (h : FiniteCutoffs F) := avg F h fun E => (F.rank E : ℝ)

def prob (h : FiniteCutoffs F) (P : ℕ → Prop) : ℝ → ℝ := by
  classical
  exact avg F h fun E => if P (F.rank E) then 1 else 0

def AbsoluteBounds (h : FiniteCutoffs F) (B : ℝ) : Prop :=
  limsup (rankAvg F h) atTop ≤ 21 / 20 - 3 / 10 * B ∧
  19 / 24 + B / 12 ≤ liminf (prob F h (· ≤ 1)) atTop ∧
  3 / 8 * B ≤ liminf (prob F h (· = 0)) atTop ∧
  19 / 40 * B ≤ liminf (prob F h (· = 1)) atTop

def CorankBounds (h : FiniteCutoffs F) (B : ℝ) : Prop :=
  limsup (rankAvg F h) atTop ≤ 21 / 20 - B / 5 ∧
  B / 4 ≤ liminf (prob F h (· = 0)) atTop ∧
  (NumberField.IsTotallyReal K →
    limsup (rankAvg F h) atTop ≤ 21 / 20 - 3 / 10 * B ∧
    3 / 8 * B ≤ liminf (prob F h (· = 0)) atTop)

/-- Nonnegative averages also need an eventual upper bound for a real limsup. -/
def RankTarget (P : FiniteCutoffs F → ℝ → Prop) : Prop :=
  ∃ h : FiniteCutoffs F, Populated F h ∧ IsBoundedUnder (· ≤ ·) atTop (rankAvg F h) ∧
    ∃ B : ℝ, Tendsto (matched F h) atTop (𝓝 B) ∧ 0 < B ∧ P h B

def RankGoal : Prop := RankTarget F (AbsoluteBounds F)
def RankWithoutShaGoal : Prop := RankTarget F (CorankBounds F)

/-- Finite-subgroup to full-orbit transfer. The index can depend on ε but
must be fixed before taking X to infinity. No attainment of the supremum. -/
theorem matchingLimit {ι : Type} (b : ι → ℝ → ℝ) (κ : ι → ℝ) (B : ℝ → ℝ)
    (hlim : ∀ i, Tendsto (b i) atTop (𝓝 (κ i)))
    (hunit : ∀ i, κ i ≤ 1) (hpos : ∃ i, 0 < κ i)
    (hsub : ∀ i, ∀ᶠ X in atTop, b i X ≤ B X)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ᶠ X in atTop, B X ≤ b i X + ε) :
    Tendsto B atTop (𝓝 (sSup (Set.range κ))) ∧ 0 < sSup (Set.range κ) := by
  obtain ⟨j, hj⟩ := hpos
  have hb : BddAbove (Set.range κ) := ⟨1, by rintro _ ⟨i, rfl⟩; exact hunit i⟩
  have hs (i : ι) : κ i ≤ sSup (Set.range κ) := le_csSup hb ⟨i, rfl⟩
  refine ⟨tendsto_order.2 ⟨?_, ?_⟩, hj.trans_le (hs j)⟩
  · intro a ha
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ :=
      exists_lt_of_lt_csSup (s := Set.range κ) ⟨κ j, j, rfl⟩ ha
    filter_upwards [(hlim i).eventually_const_lt hi, hsub i] with X hx hX
    exact hx.trans_le hX
  · intro a ha
    obtain ⟨i, hi⟩ := htail ((a - sSup (Set.range κ)) / 2) (by linarith)
    have hgap : κ i < a - (a - sSup (Set.range κ)) / 2 := by linarith [hs i]
    filter_upwards [(hlim i).eventually_lt_const hgap, hi] with X hx hX
    linarith

theorem closed_absolute (h : FiniteCutoffs F) : IsClosed {x | AbsoluteBounds F h x} := by
  simp only [AbsoluteBounds, Set.ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop

theorem closed_corank (h : FiniteCutoffs F) : IsClosed {x | CorankBounds F h x} := by
  by_cases ht : NumberField.IsTotallyReal K
  · simp only [CorankBounds, ht, true_implies, Set.ofPred_and]
    repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop
  · simp only [CorankBounds, ht, false_implies, and_true, Set.ofPred_and]
    repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop

section Transfer

variable {ι : Type} (h : FiniteCutoffs F) (hne : Populated F h)
    (hbd : IsBoundedUnder (· ≤ ·) atTop (rankAvg F h))
    (b : ι → ℝ → ℝ) (κ : ι → ℝ)
    (hlim : ∀ i, Tendsto (b i) atTop (𝓝 (κ i)))
    (hunit : ∀ i, κ i ≤ 1) (hpos : ∃ i, 0 < κ i)
    (hsub : ∀ i, ∀ᶠ X in atTop, b i X ≤ matched F h X)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ᶠ X in atTop, matched F h X ≤ b i X + ε)

include hne hbd hlim hunit hpos hsub htail

/-- Pass fixed-subgroup bounds to the limiting matched proportion using closedness. -/
theorem rankTarget_of_finite (P : FiniteCutoffs F → ℝ → Prop)
    (hclosed : IsClosed {x | P h x}) (hfinite : ∀ i, P h (κ i)) :
    RankTarget F P := by
  obtain ⟨ht, hp⟩ := matchingLimit b κ (matched F h) hlim hunit hpos hsub htail
  refine ⟨h, hne, hbd, _, ht, hp, ?_⟩
  have hsubset : Set.range κ ⊆ {x | P h x} := by rintro _ ⟨i, rfl⟩; exact hfinite i
  obtain ⟨j, _⟩ := hpos
  exact closure_minimal hsubset hclosed
    (csSup_mem_closure ⟨κ j, j, rfl⟩ ⟨1, by rintro _ ⟨i, rfl⟩; exact hunit i⟩)

theorem rankGoal_of_finite (hfinite : ∀ i, AbsoluteBounds F h (κ i)) : RankGoal F :=
  rankTarget_of_finite F h hne hbd b κ hlim hunit hpos hsub htail
    (AbsoluteBounds F) (closed_absolute F h) hfinite

theorem rankWithoutShaGoal_of_finite (hfinite : ∀ i, CorankBounds F h (κ i)) :
    RankWithoutShaGoal F :=
  rankTarget_of_finite F h hne hbd b κ hlim hunit hpos hsub htail
    (CorankBounds F) (closed_corank F h) hfinite

end Transfer

theorem average_lt_one (h : FiniteCutoffs F) {B : ℝ} (hb : 1 / 6 < B)
    (ha : AbsoluteBounds F h B) : limsup (rankAvg F h) atTop < 1 := by
  linarith [ha.1]

theorem average_lt_baseline (h : FiniteCutoffs F) {B : ℝ} (hb : 0 < B)
    (ha : CorankBounds F h B) : limsup (rankAvg F h) atTop < 21 / 20 := by
  linarith [ha.1]

end SelmerRank
