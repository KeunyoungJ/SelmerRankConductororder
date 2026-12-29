import SelmerRank.RankLimits

set_option autoImplicit false

noncomputable section
open Filter
open scoped Topology Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- A partition of the ambient isomorphism classes refining full twist orbits.
The eligible fibers omit j = 0 and 1728. The construction from a finite
subgroup and its correspondence with arithmetic twists are separate lemmas. -/
structure TwistPartition (K : Type) [Field K] where
  Key : Type
  key : IsoClass K → Key
  full : Key → Orbit K
  respects : ∀ E, full (key E) = orbit E
  active : Key → Bool

variable (F : Family K) (h : FiniteCutoffs F)

def partitionWeight (P : TwistPartition K) (X : ℝ) (E : IsoClass K) : ℝ :=
  matchingWeight (sample F h X) P.key F.negative P.active E

theorem partitionWeight_bounds (P : TwistPartition K) (X : ℝ) (E : IsoClass K) :
    0 ≤ partitionWeight F h P X E ∧ partitionWeight F h P X E ≤ 1 :=
  matchingWeight_bounds _ _ _ _ _

theorem full_weight_eq_matched (X : ℝ) :
    mean (sample F h X) (matchingWeight (sample F h X) orbit F.negative (fun _ => true)) =
      matched F h X := by
  rw [matchingWeight_mean_full]
  unfold matched matchedCount signCount
  have heq (j : Orbit K) (b : Bool) :
      signFiber (sample F h X) orbit F.negative j b =
        (sample F h X).filter (fun E => orbit E = j ∧ F.negative E = b) := by
    ext E
    simp [signFiber, fiber, and_assoc]
  simp only [heq]
  congr
  exact Subsingleton.elim _ _

theorem partitionWeight_le_matched (P : TwistPartition K) (X : ℝ) :
    weightAverage F h (partitionWeight F h P) X ≤ matched F h X := by
  rw [← full_weight_eq_matched F h X]
  have hh := matched_mono (sample F h X) P.key F.negative P.active P.full
  have heq : P.full ∘ P.key = orbit := funext P.respects
  rw [heq] at hh
  exact div_le_div_of_nonneg_right hh (by positivity)

theorem partitionWeight_limit_le_one (P : TwistPartition K) (κ : ℝ)
    (hne : Populated F h)
    (hl : Tendsto (weightAverage F h (partitionWeight F h P)) atTop (𝓝 κ)) : κ ≤ 1 := by
  apply le_of_tendsto hl
  filter_upwards [hne] with X hX
  change mean (sample F h X) (partitionWeight F h P X) ≤ 1
  rw [← mean_const (sample F h X) hX (1 : ℝ)]
  exact mean_mono _ fun E _ => (partitionWeight_bounds F h P X E).2

def RelativeParity (P : TwistPartition K) (n : IsoClass K → ℕ) : Prop :=
  ∀ x y, P.key x = P.key y → P.active (P.key x) = true →
    (parity (n x) = parity (n y) ↔ F.negative x = F.negative y)

theorem partitionParity (P : TwistPartition K) (n : IsoClass K → ℕ)
    (hp : RelativeParity F P n) (X : ℝ) :
    mean (sample F h X) (fun E => partitionWeight F h P X E * parity (n E)) =
      weightAverage F h (partitionWeight F h P) X / 2 :=
  parityWeight_mean _ _ _ _ _ (fun x _ y _ => hp x y)

theorem meanGoal_five (hg : MeanGoal F) : Tendsto (selmerAverage F h 5) atTop (𝓝 6) := by
  obtain ⟨h', _, _, δ, hδ, _, _, _, h5⟩ := hg
  have h5' : ErrorAt F h δ 5 6 := h5
  have hz := h5'.trans_tendsto (tendsto_rpow_neg_atTop hδ)
  have ht := hz.add_const (6 : ℝ)
  simpa [ErrorAt, selmerAverage] using ht

section Assembly

variable {I : Type} (P : I → TwistPartition K) (κ : I → ℝ)
variable (hne : Populated F h)
variable (hq : Tendsto (selmerAverage F h 5) atTop (𝓝 6))
variable (hs : ∀ E, (5 : ℝ)^(F.rank E) ≤ selmerSize F 5 E)
variable (hb : ∀ i, Tendsto (weightAverage F h (partitionWeight F h (P i))) atTop (𝓝 (κ i)))
variable (ht : ∀ i, Tendsto (weightedSelmer F h (partitionWeight F h (P i)) 5) atTop (𝓝 (6*κ i)))
variable (hpos : ∃ i, 0 < κ i)
variable (htail : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ᶠ X in atTop,
    matched F h X ≤ weightAverage F h (partitionWeight F h (P i)) X + ε)

include hne hq hs hb ht hpos htail in
theorem rankGoal_of_partitions (hp : ∀ i, RelativeParity F (P i) F.rank) : RankGoal F := by
  apply rankGoal_of_finite F h hne (rankAvg_bounded F h hq hs hne)
    (fun i => weightAverage F h (partitionWeight F h (P i))) κ hb
    (fun i => partitionWeight_limit_le_one F h (P i) (κ i) hne (hb i)) hpos
    (fun i => Eventually.of_forall (partitionWeight_le_matched F h (P i))) htail
  intro i
  exact absoluteLimits F h _ (κ i) hne
    (fun X E _ => partitionWeight_bounds F h (P i) X E) (hb i) hq (ht i) hs
    (Eventually.of_forall (partitionParity F h (P i) F.rank (hp i)))

include hne hq hs hb ht hpos htail in
theorem rankWithoutShaGoal_of_partitions
    (h2 : ∀ i, Tendsto (weightedSelmer F h (partitionWeight F h (P i)) 2) atTop (𝓝 (3*κ i)))
    (h4 : ∀ i, Tendsto (weightedSelmer F h (partitionWeight F h (P i)) 4) atTop (𝓝 (7*κ i)))
    (m2 u5 : IsoClass K → ℕ)
    (hm2 : ∀ E, F.rank E ≤ m2 E)
    (hD : ∀ E, (4 : ℝ)^(m2 E)-2^(m2 E) ≤ selmerSize F 4 E-selmerSize F 2 E)
    (hp2 : ∀ i, RelativeParity F (P i) m2)
    (hu5 : NumberField.IsTotallyReal K → ∀ E, F.rank E ≤ u5 E)
    (hs5 : NumberField.IsTotallyReal K → ∀ E, (5 : ℝ)^(u5 E) ≤ selmerSize F 5 E)
    (hp5 : NumberField.IsTotallyReal K → ∀ i, RelativeParity F (P i) u5) :
    RankWithoutShaGoal F := by
  apply rankWithoutShaGoal_of_finite F h hne (rankAvg_bounded F h hq hs hne)
    (fun i => weightAverage F h (partitionWeight F h (P i))) κ hb
    (fun i => partitionWeight_limit_le_one F h (P i) (κ i) hne (hb i)) hpos
    (fun i => Eventually.of_forall (partitionWeight_le_matched F h (P i))) htail
  intro i
  obtain ⟨hr,hz⟩ := mixedLimits F h _ (κ i) hne
    (fun X E _ => partitionWeight_bounds F h (P i) X E) (hb i) hq
    (weightedDifference_limit F h _ (κ i) (h2 i) (h4 i)) m2 hm2 hs hD
    (Eventually.of_forall (partitionParity F h (P i) m2 (hp2 i)))
  refine ⟨hr,hz,?_⟩
  intro hreal
  exact fiveLimits F h _ (κ i) hne
    (fun X E _ => partitionWeight_bounds F h (P i) X E) (hb i) hq (ht i)
    u5 (hu5 hreal) (hs5 hreal)
    (Eventually.of_forall (partitionParity F h (P i) u5 (hp5 hreal i)))

end Assembly

end SelmerRank
