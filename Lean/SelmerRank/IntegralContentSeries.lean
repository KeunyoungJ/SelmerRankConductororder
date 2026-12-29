import SelmerRank.UnitMultiplicity

set_option autoImplicit false
noncomputable section
open Filter NumberField
open scoped NumberField Classical nonZeroDivisors Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem integralContent_count_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ T : Finset (IntegralContent K),
      (∀ v ∈ T, (v.val.absNorm:ℝ) ≤ Y) → (T.card : ℝ) ≤ C*Y := by
  let count (Y : ℝ) := Nat.card {I : Ideal (𝓞 K) // (I.absNorm : ℝ) ≤ Y}
  have hfin (Y : ℝ) : Finite {I : Ideal (𝓞 K) // (I.absNorm : ℝ) ≤ Y} := by
    change Finite (↑{I : Ideal (𝓞 K) | (I.absNorm : ℝ) ≤ Y})
    apply Set.Finite.to_subtype
    apply (Ideal.finite_setOfPred_absNorm_le ⌈Y⌉₊).subset
    intro I hI
    exact_mod_cast hI.trans (Nat.le_ceil Y)
  have hle (Y Z : ℝ) (h : Y ≤ Z) : count Y ≤ count Z := by
    let := hfin Z
    exact Nat.card_le_card_of_injective
      (fun I : {I : Ideal (𝓞 K) // (I.absNorm : ℝ) ≤ Y} =>
        (⟨I.val,I.property.trans h⟩ : {I : Ideal (𝓞 K) // (I.absNorm : ℝ) ≤ Z}))
      (fun _ _ h => Subtype.ext (congrArg (fun x : {I : Ideal (𝓞 K) // (I.absNorm : ℝ) ≤ Z} => x.val) h))
  have ht := NumberField.Ideal.tendsto_norm_le_div_atTop K
  obtain ⟨D,hD⟩ := (show ∃ D : ℝ, ∀ᶠ Y : ℝ in atTop, (count Y : ℝ)/Y < D from
    ⟨_, ht.eventually_lt_const (lt_add_one _)⟩)
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp hD
  let Z := max Y₀ 1
  let C := max D (count Z : ℝ)
  refine ⟨C,le_trans (by positivity : (0:ℝ) ≤ count Z) (le_max_right _ _),?_⟩
  intro Y hY T hT
  let := hfin Y
  have hcard : T.card ≤ count Y := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective
      (fun v : T => (⟨v.val.val,hT v.val v.property⟩ :
        {I : Ideal (𝓞 K) // (I.absNorm : ℝ) ≤ Y}))
      (fun _ _ h => Subtype.ext (Subtype.ext
        (congrArg (fun x : {I : Ideal (𝓞 K) // (I.absNorm : ℝ) ≤ Y} => x.val) h)))
  apply (Nat.cast_le.mpr hcard).trans
  by_cases hz : Z ≤ Y
  · have hd := (div_lt_iff₀ (lt_of_lt_of_le zero_lt_one hY)).mp
      (hY₀ Y ((le_max_left _ _).trans hz))
    exact hd.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (Nat.cast_le.mpr (hle Y Z (le_of_not_ge hz))).trans
      ((le_max_right _ _).trans (le_mul_of_one_le_right (by
        exact (show (0:ℝ) ≤ count Z by positivity).trans (le_max_right _ _)) hY))


theorem integralContent_norm_series {s : ℝ} (hs : 1 < s) :
    Summable (fun c : IntegralContent K => 1 / (c.val.absNorm:ℝ)^s) := by
  obtain ⟨C,hC,h⟩ := integralContent_count_le (K := K)
  apply summable_inv_rpow_of_count (fun c : IntegralContent K => (c.val.absNorm:ℝ))
    (fun c => by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors c)
    (zero_lt_one.trans hs) hs hC (by simpa using h)
  apply Set.Finite.of_finite_image (f := fun c : IntegralContent K => c.val) _
    Subtype.val_injective.injOn
  apply (Ideal.finite_setOfPred_absNorm_le 1).subset
  rintro c ⟨d,hd,rfl⟩
  exact_mod_cast hd

end SelmerRank
