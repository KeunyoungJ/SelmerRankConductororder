import SelmerRank.CubicGrid

/-! Unipotent packing with an arbitrary number of positive roots.
The first differing root, in a triangular order, gives separation. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open MeasureTheory Set
open scoped Classical Pointwise ENNReal BigOperators
namespace SelmerRank.HigherSiegel
variable {J : Type} [Fintype J] {n : ℕ}

abbrev Grid (n : ℕ) (k : J → ℕ) := ∀ j, CubicRootGrid n (k j)

theorem grid_card (k : J → ℕ) :
    Fintype.card (Grid n k) = 4^(n * ∑ j, k j) := by
  simp only [Grid,CubicRootGrid,Fintype.card_pi,Fintype.card_fin,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ←pow_mul,←Finset.prod_pow_eq_pow_sum,Finset.sum_mul,mul_comm n]

def point (R : ℝ) {k : J → ℕ} (p : Grid n k) (j : J) := cubicRootGridPoint R (p j)

theorem point_inj [LinearOrder J] {R : ℝ} (hR : 0 ≤ R) {k : J → ℕ} (p q : Grid n k)
    (h : ∀ j, (∀ l < j, point R p l = point R q l) →
      ∀ u, |point R p j u - point R q j u| ≤ R) : p = q := by
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    exact cubicRootGridPoint_eq hR _ _ (h j fun l hl => congrArg (cubicRootGridPoint R) (ih l hl))

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

theorem packed {N : Type} [Fintype N] (P C : Subgroup G) (Ω B D : Set G)
    (hΩ : Ω ⊆ (P : Set G)) (hc : IsCompact Ω) (hC : IsCompact (C : Set G))
    (a : G) (ha : a ∈ P) (hcomm : ∀ k ∈ P, k ∈ C → Commute a k)
    (hd : ∀ g ∈ Ω, a⁻¹ * g * a ∈ D)
    (u : N → G) (hu : ∀ k, u k ∈ P)
    (hsep : ∀ k l, k ≠ l → (u k)⁻¹ * u l ∉ Ω * (C : Set G) * Ω⁻¹)
    (hb : ∀ k, a⁻¹ * u k * a ∈ B) :
    (Fintype.card N : ℝ≥0∞) * μ (siegelBand Ω a C) ≤ μ (B * D * (C : Set G)) := by
  let S := siegelBand Ω a C
  let F := fun k => (a⁻¹ * u k) • S
  have hpair : Pairwise (Function.onFun Disjoint F) := fun k l hkl =>
    siegelBand_disjoint P C Ω hΩ a ha hcomm (u k) (u l) (hu k) (hu l) (hsep _ _ hkl)
  have hcS : IsCompact S := (hc.mul isCompact_singleton).mul hC
  have hm (k) : MeasurableSet (F k) := (hcS.smul (a⁻¹ * u k)).isClosed.measurableSet
  have hsub : (⋃ k, F k) ⊆ B * D * (C : Set G) := Set.iUnion_subset fun k => siegelBand_subset hd (hb k)
  have he (k) : μ (F k)=μ S := measure_smul μ _ S
  have hh := measure_mono (μ:=μ) hsub
  rw [measure_iUnion hpair hm,tsum_fintype] at hh
  simpa only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hh

theorem bands [LinearOrder J] {I : Type} (P C : Subgroup G) (Ω D : Set G)
    (hΩ : Ω ⊆ (P : Set G)) (hc : IsCompact Ω) (hC : IsCompact (C : Set G)) (hD : IsCompact D)
    (a : I → G) (k : I → J → ℕ) (ha : ∀ i, a i ∈ P)
    (hcomm : ∀ i g, g ∈ P → g ∈ C → Commute (a i) g)
    (hd : ∀ i g, g ∈ Ω → (a i)⁻¹ * g * a i ∈ D)
    (u : (J → Fin n → ℝ) → G) (huc : Continuous u) (hu : ∀ x, u x ∈ P)
    (R : ℝ) (hR : 0 ≤ R)
    (hsep : ∀ x y, (u x)⁻¹ * u y ∈ Ω * (C : Set G) * Ω⁻¹ →
      ∀ j, (∀ l < j, x l = y l) → ∀ t, |x j t - y j t| ≤ R)
    (hcon : ∀ i x, (a i)⁻¹ * u x * a i = u (fun j => (4:ℝ)⁻¹^(k i j) • x j)) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ i,
      μ (siegelBand Ω (a i) C) ≤ ENNReal.ofReal (V * Real.exp (-((n * ∑ j, k i j:ℕ):ℝ)*Real.log 4)) := by
  let L := Icc (0:J → Fin n → ℝ) (fun _ _ => R+1)
  let B := u '' L
  have hB : IsCompact B := isCompact_Icc.image huc
  let W := μ (B * D * (C:Set G))
  have hW : W ≠ ⊤ := ((hB.mul hD).mul hC).measure_lt_top.ne
  refine ⟨W.toReal,ENNReal.toReal_nonneg,fun i => ?_⟩
  let U := fun p : Grid n (k i) => u (point R p)
  have hp := packed μ P C Ω B D hΩ hc hC (a i) (ha i) (hcomm i) (hd i) U (fun _ => hu _)
    (fun p q hp h => hp (point_inj hR p q (hsep _ _ h))) (fun p => by
      rw [show U p = u (point R p) from rfl,hcon]
      exact ⟨_,⟨fun j => (cubicRootGridPoint_bound hR (p j)).1,
        fun j => (cubicRootGridPoint_bound hR (p j)).2⟩,rfl⟩)
  have hcard : Fintype.card (Grid n (k i)) = 4^(n * ∑ j, k i j) := by
    simpa using grid_card (n:=n) (k i)
  rw [hcard,Nat.cast_pow,Nat.cast_ofNat] at hp
  rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hW,ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat,←div_eq_mul_inv]
  apply (ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness))).mpr
  rw [mul_comm]
  exact hp

end SelmerRank.HigherSiegel
