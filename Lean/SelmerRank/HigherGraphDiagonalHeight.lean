import SelmerRank.FixedFieldVojta

/-! The exceptional divisor of the diagonal contributes one more
copy of the relative exceptional height to the log canonical height. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField Filter
open scoped NumberField Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]

def diagonalWeight : ProjectiveWeight := ⟨-2,1,-1⟩

theorem field_diagonal_height (x : Fin n → K) (hx : affine x ≠ 0) :
    fieldDifferenceHeight (diagonalWeight.bundle n).difference (fieldGraphMorphism x hx) =
      graphExceptionalHeight x := by
  rw [fieldWeight_height]
  simp [diagonalWeight,graphExceptionalHeight]
  ring

theorem field_full_log_height (hn : 2 ≤ n) (x : Fin n → K) (hx : affine x ≠ 0) :
    fieldDifferenceHeight (((logWeight n).tensor diagonalWeight).bundle n).difference
      (fieldGraphMorphism x hx) =
      graphBaseHeight x + ((n:ℝ)-1)*graphExceptionalHeight x := by
  rw [fieldWeight_height,logWeight_formula hn]
  simp [ProjectiveWeight.tensor,diagonalWeight,graphExceptionalHeight]
  ring

omit [NumberField K] in
private theorem tupleNorm_pair (a : AbsoluteValue K ℝ) (u : K) :
    tupleNorm a ![u,1] = projectiveNormFactor a u := by
  apply le_antisymm
  · apply ciSup_le
    intro i
    fin_cases i <;> simp [projectiveNormFactor]
  · apply max_le
    · exact le_ciSup (Finite.bddAbove_range (fun i : Fin 2 => a (![u,1] i))) 0
    · simpa using le_ciSup (Finite.bddAbove_range (fun i : Fin 2 => a (![u,1] i))) 1

theorem graphExceptionalHeight_cover (x : Fin n → K)
    (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1) (hne : ∃ i j, x i ≠ x j)
    (T₀ : Finset (FinitePlace K)) :
    ∃ T : Finset (FinitePlace K), T₀ ⊆ T ∧
      graphExceptionalHeight x = placeSum T (fun a => Real.log (localExceptionalFactor a x)) := by
  have h0 := lines_ne_zero x x ⟨0,(hx 0).1⟩
  have hinf := lines_ne_zero x 1 ⟨0,one_ne_zero⟩
  have h1 := lines_ne_zero x (fun i => x i-1) ⟨0,sub_ne_zero.mpr (hx 0).2⟩
  have hm := minors_ne_zero x hne
  have hbase : ∀ᶠ v : FinitePlace K in cofinite, ∀ i, projectiveNormFactor v.val (x i) = 1 := by
    rw [eventually_all]
    intro i
    simpa only [tupleNorm_pair] using tupleNorm_cofinite (by simp : ![x i,1] ≠ 0)
  have hall : ∀ᶠ v : FinitePlace K in cofinite,
      (∀ i, projectiveNormFactor v.val (x i) = 1) ∧
      tupleNorm v.val (lines x x) = 1 ∧ tupleNorm v.val (lines x 1) = 1 ∧
      tupleNorm v.val (lines x (fun i => x i-1)) = 1 ∧ tupleNorm v.val (minors x) = 1 := by
    filter_upwards [hbase,tupleNorm_cofinite h0,tupleNorm_cofinite hinf,tupleNorm_cofinite h1,
      tupleNorm_cofinite hm] with v hv h₀ hi h₁ hₘ
    exact ⟨hv,h₀,hi,h₁,hₘ⟩
  let S := (eventually_cofinite.mp hall).toFinset
  let T := T₀ ∪ S
  have hT (v : FinitePlace K) (hv : v ∉ T) := not_not.mp
    (fun h => hv (Finset.mem_union_right T₀ ((eventually_cofinite.mp hall).mem_toFinset.mpr h)))
  refine ⟨T,Finset.subset_union_left,?_⟩
  have hb : graphBaseHeight x = placeSum T (fun a => Real.log (productNorm a x)) := by
    unfold graphBaseHeight
    have he (i : Fin n) := logHeight₁_eq_placeSum (x i) T (fun v hv => (hT v hv).1 i)
    simp_rw [he,← placeSum_sum]
    congr 1
    funext a
    rw [productNorm,Real.log_prod (fun i _ => (projectiveNormFactor_pos a (x i)).ne')]
  rw [graphExceptionalHeight,hb,logHeight_eq_placeSum h0 T (fun v hv => (hT v hv).2.1),
    logHeight_eq_placeSum hinf T (fun v hv => (hT v hv).2.2.1),
    logHeight_eq_placeSum h1 T (fun v hv => (hT v hv).2.2.2.1),
    logHeight_eq_placeSum hm T (fun v hv => (hT v hv).2.2.2.2),
    ← placeSum_mul,← placeSum_add,← placeSum_add,← placeSum_add,← placeSum_sub]
  congr 1
  funext a
  rw [directions_norm_relation a x hne,Real.log_div
    (mul_ne_zero (mul_ne_zero (tupleNorm_pos _ h0).ne' (tupleNorm_pos _ hinf).ne') (tupleNorm_pos _ h1).ne')
    (mul_ne_zero (pow_ne_zero _ (productNorm_pos _ _).ne') (tupleNorm_pos _ hm).ne'),
    Real.log_mul (mul_ne_zero (tupleNorm_pos _ h0).ne' (tupleNorm_pos _ hinf).ne') (tupleNorm_pos _ h1).ne',
    Real.log_mul (tupleNorm_pos _ h0).ne' (tupleNorm_pos _ hinf).ne',
    Real.log_mul (pow_ne_zero _ (productNorm_pos _ _).ne') (tupleNorm_pos _ hm).ne',Real.log_pow]
  ring


theorem unmarked_coordinate (v : FinitePrime K) {u : K} (hu : u ≠ 0 ∧ u ≠ 1)
    (h : v ∉ markedRadicalSupport u) :
    markedChart v u = .other ∧ integralOrder v u = 0 := by
  simp only [markedRadicalSupport,Finset.mem_union,mem_coeffSupport,not_or,not_not] at h
  have ha : v.valuation K u = 1 := by rw [valuation_eq_exp_coeffOrder v hu.1,h.1]; simp
  have hb : v.valuation K (1-u) = 1 := by
    rw [valuation_eq_exp_coeffOrder v (sub_ne_zero.mpr hu.2.symm),h.2]; simp
  have hc := valuation_eq_integralOrder v hu.1 ha.le
  rw [ha,← WithZero.exp_zero] at hc
  exact ⟨by simp [markedChart,ha,hb],by have := WithZero.exp_injective hc; omega⟩

theorem unmarked_diagonal (x : Fin n → K) (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (hd : ∃ i j, x i ≠ x j) (v : FinitePrime K)
    (hu : ∀ i, v ∉ markedRadicalSupport (x i))
    (hc : ∀ i j, v.valuation K (x i - x j) < 1) :
    Real.log (primeNorm v) ≤ Real.log (localExceptionalFactor (FinitePlace.mk v).val x) := by
  have hp (i : Fin n) := unmarked_coordinate v (hx i) (hu i)
  obtain ⟨i,j,hpos,he⟩ := chart_exceptionalFactor_eq v .other x
    (fun i => ⟨(hx i).1,(hx i).2,(hp i).1⟩) hd 0 (fun i => Nat.zero_le _)
    ⟨0,(hp 0).2⟩
  change 0 < FinitePlace.mk v (x i - x j) at hpos
  have hz : x i - x j ≠ 0 := fun h => by rw [h,map_zero] at hpos; exact lt_irrefl _ hpos
  have ht := hc i j
  rw [valuation_eq_exp_coeffOrder v hz,← WithZero.exp_zero,WithZero.exp_lt_exp] at ht
  rw [he,chartCoordinate,chartCoordinate,finitePlace_eq_zpow v hz]
  apply Real.log_le_log (primeNorm_pos v)
  simp only [Nat.cast_zero,neg_zero,zpow_zero,one_div,← zpow_neg,neg_neg]
  simpa using zpow_le_zpow_right₀ (primeNorm_one_le v) (show (1:ℤ) ≤ coeffOrder v (x i-x j) by omega)


theorem exceptional_sum_bound (x : Fin n → K) (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (hd : ∃ i j, x i ≠ x j) (T : Finset (FinitePlace K)) :
    ∑ v ∈ T, Real.log (localExceptionalFactor v.val x) ≤
      graphExceptionalHeight x + (Module.finrank ℚ K:ℝ)*Real.log 4 := by
  obtain ⟨U,hU,h⟩ := graphExceptionalHeight_cover x hx hd T
  rw [h,placeSum]
  have hf (v : FinitePlace K) : 0 ≤ Real.log (localExceptionalFactor v.val x) :=
    Real.log_nonneg (exceptionalFactor_nonarch_ge v.val (fun a b => v.add_le a b) x hx hd)
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hU (f := fun v =>
    Real.log (localExceptionalFactor v.val x)) (fun v _ _ => hf v)
  have ha (v : InfinitePlace K) :
      -Real.log 4 ≤ Real.log (localExceptionalFactor v.val x) := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ) < 1/4) (exceptionalFactor_arch_ge v.val x hx hd)
    simpa [one_div,Real.log_inv] using hh
  have hh : - (Module.finrank ℚ K:ℝ)*Real.log 4 ≤
      ∑ v : InfinitePlace K, (v.mult:ℝ)*Real.log (localExceptionalFactor v.val x) := by
    calc
      _ = ∑ v : InfinitePlace K, (v.mult:ℝ)*(-Real.log 4) := by
        rw [← Finset.sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq]
        ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (ha v) (Nat.cast_nonneg _)
  linarith

theorem diagonal_count_bound (x : Fin n → K) (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (hd : ∃ i j, x i ≠ x j) (v₀ : FinitePrime K) (T : Finset (FinitePrime K))
    (h₀ : v₀ ∉ T) (hc : ∀ v ∈ T, (∃ i, v ∈ markedRadicalSupport (x i)) ∨
      (∀ i j, v.valuation K (x i - x j) < 1)) :
    ∑ v ∈ T, Real.log (primeNorm v) ≤
      (∑ i, Real.log (markedRadical (x i))) + graphExceptionalHeight x -
        Real.log (localExceptionalFactor (FinitePlace.mk v₀).val x) +
        (Module.finrank ℚ K:ℝ)*Real.log 4 := by
  let R := (Finset.univ : Finset (Fin n)).biUnion (fun i => markedRadicalSupport (x i))
  let l (v : FinitePrime K) := Real.log (localExceptionalFactor (FinitePlace.mk v).val x)
  have hl (v : FinitePrime K) : 0 ≤ l v :=
    Real.log_nonneg (exceptionalFactor_nonarch_ge _ (fun a b => (FinitePlace.mk v).add_le a b) x hx hd)
  have hr : ∑ v ∈ R, Real.log (primeNorm v) ≤ ∑ i, Real.log (markedRadical (x i)) := by
    simp_rw [log_radical_eq_sum]
    exact sum_biUnion_nonneg_le _ _ _ (fun v => Real.log_nonneg (primeNorm_one_le v))
  have hs : ∑ v ∈ T, Real.log (primeNorm v) ≤
      (∑ v ∈ R, Real.log (primeNorm v)) + ∑ v ∈ T, l v := by
    rw [← Finset.sum_filter_add_sum_filter_not T (· ∈ R) (fun v => Real.log (primeNorm v))]
    apply add_le_add
    · exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => (Finset.mem_filter.mp hv).2)
        (fun v _ _ => Real.log_nonneg (primeNorm_one_le v))
    · refine (Finset.sum_le_sum fun v hv => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun v _ _ => hl v))
      obtain ⟨hv,hv'⟩ := Finset.mem_filter.mp hv
      have hu (i : Fin n) : v ∉ markedRadicalSupport (x i) :=
        fun h => hv' (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
      exact unmarked_diagonal x hx hd v hu ((hc v hv).resolve_left (fun h => h.elim fun i hi => hu i hi))
  let e := (FinitePlace.equivHeightOneSpectrum (K := K)).symm
  have he := exceptional_sum_bound x hx hd ((insert v₀ T).map e.toEmbedding)
  rw [Finset.sum_map,Finset.sum_insert h₀] at he
  change l v₀ + ∑ v ∈ T, l v ≤ _ at he
  change _ ≤ _ + _ - l v₀ + _
  linarith

end SelmerRank.HigherRecord
