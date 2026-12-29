import SelmerRank.TwistCells
import SelmerRank.CocycleFields
import SelmerRank.CorankArithmetic

/-! Separate uses of the same disjoint cells for the two rank goals. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Classical

namespace SelmerRank.TwistCells

variable {K : Type} [Field K] [NumberField K] {hC : LocalConductorInput K}
    {R : LocalRootNumberInput hC} {H : HilbertInput K}
    {h : FiniteCutoffs (rootFamily R)}
    {I : FiniteTwistGroup K → Type} (Q : ∀ G, TwistCells R H G (I G))
    (hne : Populated (rootFamily R) h)
    (h1 : ∀ G, (Q G).LowerCounts (rootFamily R) h (fun _ => 1) 1)
    (hp : ∃ G, 0 < (Q G).κ)
    (hMW : MordellWeilInput K) (hG : GeometricMultiplicationInput K)
    (hfin : ∀ E, Finite ((rootFamily R).selmer 5 E))
    (ht : Tendsto (selmerAverage (rootFamily R) h 5) atTop (𝓝 6))

include hne h1 hp hMW hG hfin ht in
/-- Rank bounds with absolute parity. Absolute algebraic rank parity is a separate obligation. -/
theorem rank_of_cells
    (h5 : ∀ G, (Q G).LowerCounts (rootFamily R) h (selmerSize (rootFamily R) 5) 6)
    (hpar : ∀ E, rootNegative R E = decide (classRank K E % 2 = 1)) :
    RankGoal (rootFamily R) := by
  apply rankGoal_of_five_limits _ _ (matching Q hne h1 hp) hne ht
    (selmerPointFamily_rank_bound _ _ hMW
      (fun E => divisionPoint_of_geometric_multiplication hG E (by decide)) hfin) _ hpar
  exact fun G => (Q G).weighted (fun _ => by positivity) (h5 G) ht

include hne h1 hp hMW hG hfin ht in
/-- Rank bounds without Sha finiteness. For the totally real branch take the 5-corank itself.
Only the factors at 2,4 and a lower bound at 5 are needed. -/
theorem rankWithoutSha_of_cells
    (hDavg : Tendsto (avg (rootFamily R) h
      (fun E => selmerSize (rootFamily R) 4 E - selmerSize (rootFamily R) 2 E)) atTop (𝓝 4))
    (hD : ∀ G, (Q G).LowerCounts (rootFamily R) h
      (fun E => selmerSize (rootFamily R) 4 E - selmerSize (rootFamily R) 2 E) 4)
    (h5 : NumberField.IsTotallyReal K → ∀ G,
      (Q G).LowerCounts (rootFamily R) h (selmerSize (rootFamily R) 5) 6)
    (m₂ m₅ : IsoClass K → ℕ)
    (hr₂ : ∀ E, classRank K E ≤ m₂ E)
    (hf₂ : ∀ E, ∃ A B : ℝ, 1 ≤ A ∧ A ≤ B ∧
      selmerSize (rootFamily R) 2 E = 2^(m₂ E)*A ∧ selmerSize (rootFamily R) 4 E = 4^(m₂ E)*B)
    (hp₂ : ∀ G : FiniteTwistGroup K, RelativeParity (rootFamily R) (twistPartition G.val) m₂)
    (hr₅ : NumberField.IsTotallyReal K → ∀ E, classRank K E ≤ m₅ E)
    (hs₅ : NumberField.IsTotallyReal K → ∀ E, (5:ℝ)^(m₅ E) ≤ selmerSize (rootFamily R) 5 E)
    (hp₅ : NumberField.IsTotallyReal K → ∀ E, rootNegative R E = decide (m₅ E % 2 = 1)) :
    RankWithoutShaGoal (rootFamily R) := by
  have hd (E : IsoClass K) : (4:ℝ)^(m₂ E) - 2^(m₂ E) ≤
      selmerSize (rootFamily R) 4 E - selmerSize (rootFamily R) 2 E := by
    obtain ⟨A,B,ha,hb,h₂,h₄⟩ := hf₂ E
    exact difference_of_kummer_sizes _ _ _ A B ha hb h₂ h₄
  have hnon (E : IsoClass K) : 0 ≤ selmerSize (rootFamily R) 4 E - selmerSize (rootFamily R) 2 E :=
    (sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) (by norm_num) _)).trans (hd E)
  refine rankWithoutShaGoal_of_mixed_limits _ _ (matching Q hne h1 hp) hne ht
    (selmerPointFamily_rank_bound _ _ hMW
      (fun E => divisionPoint_of_geometric_multiplication hG E (by decide)) hfin)
    (fun G => (Q G).weighted hnon (hD G) hDavg)
    (fun hreal G => (Q G).weighted (fun _ => by positivity) (h5 hreal G) ht)
    m₂ m₅ hr₂ hd hp₂ hr₅ hs₅ ?_
  intro hreal G E E' _ _
  change _ ↔ rootNegative R E = rootNegative R E'
  rw [hp₅ hreal E,hp₅ hreal E']
  have hm (e : IsoClass K) : m₅ e % 2 = 0 ∨ m₅ e % 2 = 1 := by omega
  rcases hm E with hx|hx <;> rcases hm E' with hy|hy <;> simp [parity,hx,hy]

end SelmerRank.TwistCells
