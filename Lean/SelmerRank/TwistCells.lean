import SelmerRank.CellTransfer
import SelmerRank.ClassTwistFlags
import SelmerRank.PowerSelmerFinite

/-! H, lem:balanced and lem:sup. The index can retain the whole finite
record. It need not have a finite range. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    {R : LocalRootNumberInput hC} {H : HilbertInput K}

abbrev rootFamily {hC : LocalConductorInput K} (R : LocalRootNumberInput hC) : Family K :=
  (actualConductorData hC).family (rootNegative R)

structure TwistCells {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (I : Type) extends SampleCells K I where
  flags : I → Γ.val → Bool × Bool
  agrees : ∀ i X, 0 < X → ∀ E, inside i X E →
    regularClass E = true ∧ classTwistTest R H Γ X E = flags i
  bounded : ∀ i, ∃ a : ℝ, 0 < a ∧ ∃ B : ℝ, ∀ X, 0 < X → ∀ E, inside i X E →
    a ≤ ((rootFamily R).norm E : ℝ) / X ∧ additiveProduct (tameAdditiveSet E) ≤ B

omit [NumberField K] in
theorem flagWeight_bounds (Γ : FiniteTwistGroup K) (b : Γ.val → Bool × Bool) :
    0 ≤ flagWeight Γ b ∧ flagWeight Γ b ≤ 1 := by
  unfold flagWeight
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast min_le_left _ _) (by positivity)⟩

omit [NumberField K] in
theorem flagWeight_pos (Γ : FiniteTwistGroup K) (b : Γ.val → Bool × Bool)
    (h₀ : ∃ d, b d = (true,false)) (h₁ : ∃ d, b d = (true,true)) : 0 < flagWeight Γ b := by
  let := Γ.property
  let := Fintype.ofFinite Γ.val
  have pos (t : Bool) (ht : ∃ d, b d = (true,t)) : 0 < flagCount Γ b t := by
    obtain ⟨d,hd⟩ := ht
    exact Finset.card_pos.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩
  exact div_pos (by exact_mod_cast lt_min (pos false h₀) (pos true h₁))
    (by exact_mod_cast pos false h₀)

namespace TwistCells

variable {Γ : FiniteTwistGroup K} {J : Type} (P : TwistCells R H Γ J)
    {h : FiniteCutoffs (rootFamily R)}

def κ : ℝ := P.expectation (fun i => flagWeight Γ (P.flags i))

theorem positive {i : J} (hi : 0 < P.mass i)
    (h₀ : ∃ d, P.flags i d = (true,false)) (h₁ : ∃ d, P.flags i d = (true,true)) :
    0 < P.κ := by
  have hs := (P.hasSum_weight _ (fun j => flagWeight_bounds Γ (P.flags j))).summable
  have hle := hs.sum_le_tsum {i} (fun j _ => mul_nonneg (flagWeight_bounds Γ _).1 (P.nonneg j))
  rw [Finset.sum_singleton] at hle
  exact (mul_pos (flagWeight_pos Γ _ h₀ h₁) hi).trans_le hle

theorem weighted {u : IsoClass K → ℝ} {σ : ℝ} (hu : ∀ E, 0 ≤ u E)
    (hl : P.LowerCounts (rootFamily R) h u σ)
    (ht : Tendsto (avg (rootFamily R) h u) atTop (𝓝 σ)) :
    Tendsto (weightAverage (rootFamily R) h
      (fun X E => subgroupWeight (rootFamily R) h Γ X E * u E)) atTop (𝓝 (σ*P.κ)) := by
  apply P.transfer hu hl ht _ (fun i => flagWeight_bounds Γ (P.flags i))
    (subgroupWeight (rootFamily R) h Γ)
    (fun X E _ => partitionWeight_bounds _ _ (twistPartition Γ.val) X E)
  intro i X hX E _ hi
  obtain ⟨hr,hf⟩ := P.agrees i X hX E hi
  rw [classSubgroupWeight_test R H Γ h X hX,ite_eq_left hr,hf]

theorem safe (i : J) :
    ∀ᶠ Y : ℕ in atTop, ∀ X, 0 < X → ∀ E ∈ sample (rootFamily R) h X, P.inside i X E →
      regularClass E = true ∧
      ¬smallConductorEvent (rootFamily R) ((actualConductorData hC).twistData (rootNegative R)) Y X E := by
  obtain ⟨a,ha,B,hb⟩ := P.bounded i
  let C := (actualConductorData hC).wildConstant
  have hc : 0 ≤ C := zero_le_one.trans (actualConductorData hC).wildConstant_one_le
  obtain ⟨N,hN⟩ := exists_nat_gt (C*B/a)
  filter_upwards [eventually_gt_atTop N] with Y hY
  intro X hX E _ hi
  refine ⟨(P.agrees i X hX E hi).1,not_lt.mpr ?_⟩
  obtain ⟨hT,hB⟩ := hb X hX E hi
  apply le_trans _ hT
  have hY' : (0:ℝ) < Y := by exact_mod_cast Nat.zero_lt_of_lt hY
  apply (div_le_iff₀ hY').mpr
  have hbig := (div_lt_iff₀ ha).mp (hN.trans (show (N:ℝ) < Y by exact_mod_cast hY))
  exact (mul_le_mul_of_nonneg_left hB hc).trans (by rw [mul_comm a]; exact hbig.le)

variable {I : FiniteTwistGroup K → Type} (Q : ∀ G, TwistCells R H G (I G))

def matching (hne : Populated (rootFamily R) h)
    (hl : ∀ G, (Q G).LowerCounts (rootFamily R) h (fun _ => 1) 1)
    (hp : ∃ G, 0 < (Q G).κ) : MatchingData (rootFamily R) h where
  κ := fun G => (Q G).κ
  positive := hp
  limit := by
    intro G
    have ht : Tendsto (avg (rootFamily R) h (fun _ => 1)) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (hne.mono fun X hX => (mean_const _ hX 1).symm)
    simpa only [mul_one,one_mul] using (Q G).weighted (fun _ => zero_le_one) (hl G) ht
  tail := by
    obtain ⟨G,_⟩ := hp
    exact (Q G).matching_tail hne (hl G) _ powerSelmerFiniteness_proved.square
      (fun i => (Q G).safe i)

theorem positive_limit (hne : Populated (rootFamily R) h)
    (hl : ∀ G, (Q G).LowerCounts (rootFamily R) h (fun _ => 1) 1)
    (hp : ∃ G, 0 < (Q G).κ) :
    Tendsto (matched (rootFamily R) h) atTop (𝓝 (sSup (Set.range fun G => (Q G).κ))) ∧
      0 < sSup (Set.range fun G => (Q G).κ) :=
  matching_positive_limit _ _ (matching Q hne hl hp) hne

end TwistCells
end SelmerRank
