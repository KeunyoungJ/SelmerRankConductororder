import SelmerRank.CubicBands

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Matrix NumberField NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical NumberField MatrixGroups ENNReal Pointwise

namespace SelmerRank

abbrev CubicRootGrid (n i : ℕ) := Fin n → Fin (4^i)
abbrev CubicUnipotentGrid (n i j : ℕ) :=
  CubicRootGrid n i × CubicRootGrid n j × CubicRootGrid n (i+j)

theorem cubicUnipotentGrid_card (n i j : ℕ) :
    Fintype.card (CubicUnipotentGrid n i j) = 2^cubicBandExponent n i j := by
  simp only [CubicUnipotentGrid,CubicRootGrid,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,show (4:ℕ)=2^2 by norm_num,←pow_mul,←pow_add]
  congr 1
  unfold cubicBandExponent
  ring

def cubicRootGridPoint {n i : ℕ} (R : ℝ) (p : CubicRootGrid n i) (u : Fin n) : ℝ :=
  (R+1)*(p u).val

theorem cubicRootGridPoint_eq {n i : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (p q : CubicRootGrid n i)
    (h : ∀ u, |cubicRootGridPoint R p u - cubicRootGridPoint R q u| ≤ R) :
    p = q := by
  funext u
  apply Fin.ext
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h u)
  unfold cubicRootGridPoint at h₁ h₂
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · have hh : ((p u).val:ℝ)+1 ≤ (q u).val := by exact_mod_cast h
    nlinarith
  · have hh : ((q u).val:ℝ)+1 ≤ (p u).val := by exact_mod_cast h
    nlinarith

theorem cubicRootGridPoint_bound {n i : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (p : CubicRootGrid n i) :
    (4:ℝ)⁻¹^i • cubicRootGridPoint R p ∈
      Icc (0:Fin n → ℝ) (fun _ => R+1) := by
  constructor
  · intro u
    simp only [Pi.zero_apply,Pi.smul_apply,smul_eq_mul,cubicRootGridPoint]
    positivity
  · intro u
    simp only [Pi.smul_apply,smul_eq_mul,cubicRootGridPoint,inv_pow,←div_eq_inv_mul]
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (p u).isLt.le) (by positivity)

section Group

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- The non-commuting third entry need only be controlled when the
two simple root coordinates agree. -/
theorem cubicSiegelBands_volume (P C : Subgroup G) (Ω D : Set G)
    (hΩ : Ω ⊆ (P : Set G)) (hc : IsCompact Ω) (hC : IsCompact (C : Set G)) (hD : IsCompact D)
    (a : ℕ → ℕ → G) (ha : ∀ i j, a i j ∈ P)
    (hcomm : ∀ i j k, k ∈ P → k ∈ C → Commute (a i j) k)
    (hd : ∀ i j g, g ∈ Ω → (a i j)⁻¹ * g * a i j ∈ D)
    (n : ℕ) (u : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → G)
    (huc : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) => u p.1 p.2.1 p.2.2))
    (hu : ∀ x y z, u x y z ∈ P)
    (R : ℝ) (hR : 0 ≤ R)
    (hsep : ∀ x y z x' y' z', (u x y z)⁻¹ * u x' y' z' ∈ Ω * (C : Set G) * Ω⁻¹ →
      (∀ k, |x k-x' k| ≤ R) ∧ (∀ k, |y k-y' k| ≤ R) ∧
      (x=x' → y=y' → ∀ k, |z k-z' k| ≤ R))
    (hcon : ∀ i j x y z, (a i j)⁻¹ * u x y z * a i j =
      u ((4:ℝ)⁻¹^i • x) ((4:ℝ)⁻¹^j • y) ((4:ℝ)⁻¹^(i+j) • z)) :
    ∃ V : ℝ≥0∞, V ≠ ⊤ ∧ ∀ i j,
      μ (siegelBand Ω (a i j) C) ≤ V * (2:ℝ≥0∞)⁻¹^cubicBandExponent n i j := by
  let L := Icc (0:Fin n → ℝ) (fun _ => R+1)
  let B := (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) => u p.1 p.2.1 p.2.2) ''
    (L ×ˢ L ×ˢ L)
  have hL : IsCompact L := isCompact_Icc
  have hB : IsCompact B := (hL.prod (hL.prod hL)).image huc
  refine ⟨μ (B * D * (C:Set G)),((hB.mul hD).mul hC).measure_lt_top.ne,?_⟩
  intro i j
  let e : Fin (2^cubicBandExponent n i j) ≃ CubicUnipotentGrid n i j :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,cubicUnipotentGrid_card])
  let U := fun p : CubicUnipotentGrid n i j =>
    u (cubicRootGridPoint R p.1) (cubicRootGridPoint R p.2.1) (cubicRootGridPoint R p.2.2)
  apply cubicSiegelBand_volume μ P C Ω B D hΩ hc hC _ (ha i j) (hcomm i j) (hd i j)
    n i j (U ∘ e) (fun _ => hu _ _ _)
  · intro k l hkl hmem
    have ht (p q : CubicUnipotentGrid n i j)
        (h : (U p)⁻¹ * U q ∈ Ω * (C : Set G) * Ω⁻¹) : p=q := by
      obtain ⟨h₁,h₂,h₃⟩ := hsep _ _ _ _ _ _ h
      have hx := cubicRootGridPoint_eq hR _ _ h₁
      have hy := cubicRootGridPoint_eq hR _ _ h₂
      exact Prod.ext hx (Prod.ext hy (cubicRootGridPoint_eq hR _ _
        (h₃ (congrArg (cubicRootGridPoint R) hx) (congrArg (cubicRootGridPoint R) hy))))
    exact hkl (e.injective (ht _ _ hmem))
  · intro k
    simp only [Function.comp_apply,U,hcon]
    exact ⟨⟨_,_,_⟩,⟨cubicRootGridPoint_bound hR _,cubicRootGridPoint_bound hR _,
      cubicRootGridPoint_bound hR _⟩,rfl⟩

end Group

end SelmerRank
