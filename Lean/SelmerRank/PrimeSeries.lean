import SelmerRank.ConductorProduct
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit false
noncomputable section
open Filter
open scoped NumberField Classical Topology

namespace SelmerRank

/-- Dyadic summation from a bound on every finite subset of a sublevel set.
This formulation also proves finiteness of sublevel sets when needed. -/
theorem summable_inv_rpow_of_count {ι : Type} (L : ι → ℝ)
    (hL : ∀ i, 0 < L i) {a s C : ℝ} (hs : 0 < s) (has : a < s)
    (hC : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y → ∀ T : Finset ι,
      (∀ i ∈ T, L i ≤ Y) → (T.card : ℝ) ≤ C * Y^a)
    (hsmall : {i | L i ≤ 1}.Finite) :
    Summable (fun i => 1 / L i ^ s) := by
  let b (k : ℕ) := (C * 2^a) * ((2:ℝ)^(a-s))^k
  have hb : Summable b :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2)
        (sub_neg.mpr has))).mul_left _
  have hex (i : ι) : ∃ k : ℕ, L i ≤ (2:ℝ)^(k+1) := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (L i) (by norm_num : (1:ℝ) < 2)
    exact ⟨k,hk.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))⟩
  let idx (i : ι) := Nat.find (hex i)
  refine summable_of_sum_le (fun i => div_nonneg zero_le_one (Real.rpow_nonneg (hL i).le _))
    (c := (∑ i ∈ hsmall.toFinset, 1 / L i ^ s) + ∑' k, b k) ?_
  intro T
  rw [← Finset.sum_filter_add_sum_filter_not T (fun i => L i ≤ 1)]
  apply add_le_add
  · apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => div_nonneg zero_le_one (Real.rpow_nonneg (hL i).le _))
    intro i hi
    exact hsmall.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
  · let U := T.filter (fun i => ¬ L i ≤ 1)
    have him (i : ι) (hi : i ∈ U) : idx i ∈ U.image idx :=
      Finset.mem_image_of_mem _ hi
    rw [← Finset.sum_fiberwise_of_maps_to him]
    refine le_trans ?_ (hb.sum_le_tsum (U.image idx) (fun k _ => by unfold b; positivity))
    apply Finset.sum_le_sum
    intro k _
    let V := U.filter (fun i => idx i = k)
    have hupper (i : ι) (hi : i ∈ V) : L i ≤ (2:ℝ)^(k+1) := by
      rw [← (Finset.mem_filter.mp hi).2]
      exact Nat.find_spec (hex i)
    have hlower (i : ι) (hi : i ∈ V) : (2:ℝ)^k ≤ L i := by
      rw [← (Finset.mem_filter.mp hi).2]
      have hi' : ¬ L i ≤ 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      cases he : idx i with
      | zero => simpa using (lt_of_not_ge hi').le
      | succ m =>
        have hm : m < Nat.find (hex i) := show m < idx i by omega
        exact (lt_of_not_ge (Nat.find_min (hex i) hm)).le
    have hcard := hcount ((2:ℝ)^(k+1)) (one_le_pow₀ (by norm_num)) V hupper
    calc
      ∑ i ∈ V, 1 / L i ^ s ≤ ∑ _i ∈ V, 1 / ((2:ℝ)^k)^s := by
        apply Finset.sum_le_sum
        intro i hi
        exact one_div_le_one_div_of_le (by positivity)
          (Real.rpow_le_rpow (by positivity) (hlower i hi) hs.le)
      _ = V.card * (1 / ((2:ℝ)^k)^s) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ C * ((2:ℝ)^(k+1))^a * (1 / ((2:ℝ)^k)^s) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = b k := by
        dsimp [b]
        rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num : (0:ℝ) ≤ 2),
          ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
          ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
          ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), sub_mul,
          Real.rpow_sub (by norm_num : (0:ℝ) < 2), mul_comm a (k:ℝ), mul_comm s (k:ℝ)]
        ring

variable {K : Type} [Field K] [NumberField K]

theorem finitePrime_count_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ T : Finset (FinitePrime K),
      (∀ v ∈ T, primeNorm v ≤ Y) → (T.card : ℝ) ≤ C*Y := by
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
      (fun v : T => (⟨v.val.asIdeal,hT v.val v.property⟩ :
        {I : Ideal (𝓞 K) // (I.absNorm : ℝ) ≤ Y}))
      (fun _ _ h => Subtype.ext (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
        (congrArg (fun x : {I : Ideal (𝓞 K) // (I.absNorm : ℝ) ≤ Y} => x.val) h)))
  apply (Nat.cast_le.mpr hcard).trans
  by_cases hz : Z ≤ Y
  · have hd := (div_lt_iff₀ (lt_of_lt_of_le zero_lt_one hY)).mp
      (hY₀ Y ((le_max_left _ _).trans hz))
    exact hd.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (Nat.cast_le.mpr (hle Y Z (le_of_not_ge hz))).trans
      ((le_max_right _ _).trans (le_mul_of_one_le_right (by
        exact (show (0:ℝ) ≤ count Z by positivity).trans (le_max_right _ _)) hY))

theorem primeNorm_series {s : ℝ} (hs : 1 < s) :
    Summable (fun v : FinitePrime K => 1 / primeNorm v ^ s) := by
  obtain ⟨C,hC,h⟩ := finitePrime_count_le (K := K)
  apply summable_inv_rpow_of_count primeNorm (fun v => zero_lt_one.trans_le (primeNorm_one_le v))
    (zero_lt_one.trans hs) hs hC
  · simpa using h
  · apply (smallPrimes_finite K 1).subset
    intro v hv
    change (v.asIdeal.absNorm : ℝ) ≤ 1 at hv
    exact Or.inr (by exact_mod_cast hv)

theorem primeSubset_series {s c : ℝ} (hs : 1 < s) (hc : 0 ≤ c) :
    Summable (fun T : Finset (FinitePrime K) => ∏ v ∈ T, c / primeNorm v ^ s) := by
  apply summable_finsetProd_of_summable_nonneg
  · intro v
    exact div_nonneg hc (Real.rpow_nonneg (zero_le_one.trans (primeNorm_one_le v)) _)
  · simpa only [mul_one_div] using (primeNorm_series (K := K) hs).mul_left c

end SelmerRank
