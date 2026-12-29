import SelmerRank.MarkedSpacing

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem spacing_count_of_chartDiagonal (v : FinitePrime K) {n m : ℕ} (hm : m < n)
    {τ : ℝ} (hτ : 0 < τ) (h : ChartDiagonalInequality v n m τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ S : Finset K,
      (∀ u ∈ S, u ≠ 0 ∧ u ≠ 1 ∧ spacingHeight τ u ≤ Y) →
        (S.card : ℝ) ≤ C*Y^spacingAlpha n m := by
  obtain ⟨f,b,hf,hb,hsep⟩ := separation_of_chartDiagonal v hm hτ h
  let β := spacingAlpha n m
  let q := primeNorm v
  let g := ∑' k : ℕ, (q^(-(β*τ)))^k
  have hβ := spacingAlpha_pos hm
  have hq := primeNorm_pos v
  have hg : 0 ≤ g := tsum_nonneg fun _ => by positivity
  let C := (f.totalDegree : ℝ)*(1+q/b*g)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨(Fintype.card MarkedChart : ℝ)*C, by positivity,?_⟩
  intro Y hY S hS
  have hpow : 1 ≤ Y^β := Real.one_le_rpow hY hβ.le
  have hy : 0 < Y := zero_lt_one.trans_le hY
  let A := b * Y^(-β)
  have hA : 0 < A := mul_pos hb (Real.rpow_pos_of_pos hy _)
  have hcard (c : MarkedChart) :
      ((S.filter (fun u => markedChart v u = c)).card : ℝ) ≤ C*Y^β := by
    let T := S.filter (fun u => markedChart v u = c)
    have hT (u : K) (hu : u ∈ T) : u ∈ S ∧ markedChart v u = c := Finset.mem_filter.mp hu
    have h := valuation_packing v (by omega : 0 < n) hf T (chartCoordinate c)
      (fun u hu => by
        have hh := markedChart_coordinate v ⟨(hS u (hT u hu).1).1,(hS u (hT u hu).1).2.1⟩
        rw [(hT u hu).2] at hh
        exact ⟨hh.1,hh.2.1⟩) hA (mul_pos hβ hτ) (fun x hx hne k hk hke =>
          hsep Y x c (fun i => ⟨(hS _ (hT _ (hx i)).1).1,(hS _ (hT _ (hx i)).1).2.1,
            (hT _ (hx i)).2,(hS _ (hT _ (hx i)).1).2.2⟩) hne k hk hke)
    change (T.card : ℝ) ≤ f.totalDegree*(1+q/A*g) at h
    have he : q/A = q/b*Y^β := by
      dsimp [A]
      rw [Real.rpow_neg hy.le]
      field_simp
    rw [he] at h
    refine h.trans ?_
    dsimp [C]
    nlinarith
  have hsplit := Finset.sum_card_fiberwise_eq_card_filter S (Finset.univ : Finset MarkedChart) (markedChart v)
  simp only [Finset.mem_univ,Finset.filter_true] at hsplit
  rw [← hsplit,Nat.cast_sum]
  calc
    _ ≤ ∑ _c : MarkedChart, C*Y^β := Finset.sum_le_sum (fun c _ => hcard c)
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring

/-- The marked-series estimate from the single chart inequality for n with n/(n-1)<s. -/
theorem markedSeries_of_chartDiagonal (v : FinitePrime K) {n m : ℕ} (hm : m < n)
    {τ s : ℝ} (hτ : 0 < τ) (hs : spacingAlpha n m < s) (h : ChartDiagonalInequality v n m τ) :
    Summable (markedSeriesWeight τ s : K → ℝ) := by
  obtain ⟨C,hC,hcount⟩ := spacing_count_of_chartDiagonal v hm hτ h
  have hβ := spacingAlpha_pos hm
  have hc (Y : ℝ) (hY : 1 ≤ Y) (S : Finset K) (hS : ∀ u ∈ S, spacingHeight τ u ≤ Y) :
      (S.card : ℝ) ≤ (C+2)*Y^spacingAlpha n m := by
    let U := S.filter (fun u => u ≠ 0 ∧ u ≠ 1)
    let V := S.filter (fun u => ¬ (u ≠ 0 ∧ u ≠ 1))
    have hU := hcount Y hY U (fun u hu => ⟨(Finset.mem_filter.mp hu).2.1,
      (Finset.mem_filter.mp hu).2.2,hS u (Finset.mem_filter.mp hu).1⟩)
    have hV : V.card ≤ 2 := by
      have hsub : V ⊆ ({0,1} : Finset K) := by
        intro u hu
        have hh := (Finset.mem_filter.mp hu).2
        by_cases h0 : u = 0
        · simp [h0]
        · have h1 : u = 1 := by by_contra h1; exact hh ⟨h0,h1⟩
          simp [h1]
      exact (Finset.card_le_card hsub).trans (by simp)
    have he := Finset.card_filter_add_card_filter_not (s := S) (p := fun u => u ≠ 0 ∧ u ≠ 1)
    change U.card+V.card = S.card at he
    rw [← he,Nat.cast_add]
    have hV' : (V.card : ℝ) ≤ 2 := by exact_mod_cast hV
    nlinarith [Real.one_le_rpow hY hβ.le]
  have hsmall : {u : K | spacingHeight τ u ≤ 1}.Finite := by
    by_contra h
    obtain ⟨S,hS,hcard⟩ := Set.Infinite.exists_subset_card_eq h (⌈C+2⌉₊+1)
    have hh := hc 1 le_rfl S (fun u hu => hS hu)
    rw [Real.one_rpow,mul_one,hcard,Nat.cast_add,Nat.cast_one] at hh
    linarith [Nat.le_ceil (C+2)]
  have hsum := summable_inv_rpow_of_count (spacingHeight τ : K → ℝ) (spacingHeight_pos τ)
    (hβ.trans hs) hs (by positivity : 0 ≤ C+2) hc hsmall
  apply hsum.of_nonneg_of_le (markedSeriesWeight_nonneg τ s)
  intro u
  by_cases hu : u ≠ 0 ∧ u ≠ 1
  · rw [markedSeriesWeight_eq _ _ hu]
  · rw [markedSeriesWeight,ite_eq_right hu]
    exact div_nonneg zero_le_one (Real.rpow_nonneg (spacingHeight_pos τ u).le _)

theorem exists_spacingAlpha_lt (m : ℕ) {s : ℝ} (hs : 1 < s) :
    ∃ n : ℕ, 3 ≤ n ∧ m < n ∧ spacingAlpha n m < s := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((m:ℝ)+(m:ℝ)/(s-1))
  let n := max 3 j
  have hnj : (j:ℝ) ≤ n := by exact_mod_cast (le_max_right 3 j)
  have hlt : (m:ℝ)+(m:ℝ)/(s-1) < (n:ℝ) := hj.trans_le hnj
  have hmn : (m:ℝ) < n := (le_add_of_nonneg_right (by positivity : 0 ≤ (m:ℝ)/(s-1))).trans_lt hlt
  refine ⟨n,le_max_left _ _,by exact_mod_cast hmn,?_⟩
  have hfrac : (m:ℝ)/(s-1) < (n:ℝ)-(m:ℝ) := by linarith
  have hmul := (div_lt_iff₀ (sub_pos.mpr hs)).mp hfrac
  unfold spacingAlpha
  exact (div_lt_iff₀ (sub_pos.mpr hmn)).mpr (by nlinarith)

/-- The geometric obligation after specializing the general Vojta theorem.
Only positive rational tau is required. -/
def ChartDiagonalInput (K : Type) [Field K] [NumberField K] (m : ℕ) : Prop :=
  ∃ v : FinitePrime K, ∀ (n : ℕ), 3 ≤ n → m < n → ∀ τ : ℚ, 0 < τ → τ < 1/2 →
    ChartDiagonalInequality v n m (τ:ℝ)

theorem spacingHeight_mono (u : K) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    spacingHeight τ₁ u ≤ spacingHeight τ₂ u := by
  unfold spacingHeight
  apply div_le_div_of_nonneg_left (primeSetNorm_pos _).le
    (Real.rpow_pos_of_pos (Height.mulHeight₁_pos _) _)
  exact Real.rpow_le_rpow_of_exponent_le (Height.one_le_mulHeight₁ _) (by linarith)

theorem markedSeriesConvergence_of_chartDiagonal {m : ℕ} (h : ChartDiagonalInput K m) :
    MarkedSeriesConvergence K := by
  obtain ⟨v,hv⟩ := h
  intro s τ hs hτ ht
  have ht' : τ < 1/2 := ht.trans (by
    apply (div_lt_iff₀ (by positivity : 0 < 12*s)).mpr
    linarith)
  obtain ⟨r,hr,hrτ⟩ := exists_rat_btwn hτ
  have hr' : (r:ℝ) < 1/2 := hrτ.trans ht'
  obtain ⟨n,hn,hmn,hns⟩ := exists_spacingAlpha_lt m hs
  have hsum := markedSeries_of_chartDiagonal v hmn hr hns
    (hv n hn hmn r (by exact_mod_cast hr) (by
      have he : (r:ℝ) < ((1/2:ℚ):ℝ) := by norm_num; exact hr'
      exact_mod_cast he))
  apply hsum.of_nonneg_of_le (markedSeriesWeight_nonneg τ s)
  intro u
  by_cases hu : u ≠ 0 ∧ u ≠ 1
  · rw [markedSeriesWeight_eq _ _ hu,markedSeriesWeight_eq _ _ hu]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (spacingHeight_pos _ _) _)
      (Real.rpow_le_rpow (spacingHeight_pos _ _).le (spacingHeight_mono u hrτ.le) (by linarith))
  · simp [markedSeriesWeight,hu]

end SelmerRank
