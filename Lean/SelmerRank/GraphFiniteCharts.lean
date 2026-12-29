import SelmerRank.GraphNormBounds

set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem finitePlace_eq_one_of_valuation_eq_one (v : FinitePrime K) {x : K}
    (h : v.valuation K x = 1) : FinitePlace.mk v x = 1 := by
  have hx : x ≠ 0 := (v.valuation K).ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  rw [valuation_eq_exp_coeffOrder v hx,← WithZero.exp_zero] at h
  have he := WithZero.exp_injective h
  rw [finitePlace_eq_zpow v hx,he,zpow_zero]

theorem finitePlace_le_one_of_valuation_le_one (v : FinitePrime K) {x : K}
    (h : v.valuation K x ≤ 1) : FinitePlace.mk v x ≤ 1 := by
  simpa using finitePlace_le_pow_of_valuation_le v x 0 (by simpa using h)

theorem finitePlace_lt_one_of_valuation_lt_one (v : FinitePrime K) {x : K}
    (h : v.valuation K x < 1) : FinitePlace.mk v x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [valuation_eq_exp_coeffOrder v hx,← WithZero.exp_zero,WithZero.exp_lt_exp] at h
  rw [finitePlace_eq_zpow v hx]
  simpa using (zpow_lt_zpow_right₀ (primeNorm_gt_one v) h)

theorem chart_norm_factors (v : FinitePrime K) (c : MarkedChart) {u : K}
    (hu : u ≠ 0 ∧ u ≠ 1) (hc : markedChart v u = c) :
    let a := (FinitePlace.mk v).val
    let t := chartCoordinate c u
    let M := projectiveNormFactor a u
    a u/M = (if c = .zero then a t else 1) ∧
    1/M = (if c = .infinity then a t else 1) ∧
    a (u-1)/M = (if c = .one then a t else 1) ∧
    (c = .other → a t = 1) ∧
    M = (if c = .infinity then a u else 1) := by
  let a := (FinitePlace.mk v).val
  let t := chartCoordinate c u
  let M := projectiveNormFactor a u
  have ht := markedChart_coordinate v hu
  rw [hc] at ht
  have htle : a t ≤ 1 := finitePlace_le_one_of_valuation_le_one v ht.2.1
  have ht₁ : a (1-t) = 1 := finitePlace_eq_one_of_valuation_eq_one v ht.2.2
  have hs : a (u-1) = a (1-u) := by rw [show u-1 = -(1-u) by ring,a.map_neg]
  change a u/M = (if c = .zero then a t else 1) ∧
    1/M = (if c = .infinity then a t else 1) ∧ a (u-1)/M = (if c = .one then a t else 1) ∧
    (c = .other → a t = 1) ∧ M = (if c = .infinity then a u else 1)
  cases c with
  | zero =>
    have he : t = u := rfl
    have hM : M = 1 := max_eq_right (he ▸ htle)
    change a (1-u) = 1 at ht₁
    simp [hM,hs,he,ht₁]
  | one =>
    have he : t = 1-u := rfl
    have hunit : a u = 1 := by rw [← show 1-t = u by rw [he]; ring]; exact ht₁
    have hM : M = 1 := by dsimp [M,projectiveNormFactor]; simp [hunit]
    simp [hM,hunit,hs,he]
  | infinity =>
    have he : t = u⁻¹ := rfl
    have hapos : 0 < a u := a.pos hu.1
    have hge : 1 ≤ a u := by
      rw [he,map_inv₀,inv_le_one₀ hapos] at htle
      exact htle
    have hM : M = a u := max_eq_left hge
    have hunit : a (1-u) = a u := by
      have hh : 1-u = -(u*(1-u⁻¹)) := by field_simp [hu.1]; ring
      rw [hh,a.map_neg,map_mul,← he,ht₁,mul_one]
    simp [hM,hs,hunit,he,map_inv₀,hapos.ne',one_div]
  | other =>
    have he : t = u := rfl
    have hunit : a u = 1 := by
      have h : v.valuation K u = 1 := by
        unfold markedChart at hc
        split at hc
        · contradiction
        · split at hc
          · contradiction
          · exact le_antisymm (le_of_not_gt ‹¬1 < v.valuation K u›) (le_of_not_gt ‹¬v.valuation K u < 1›)
      exact finitePlace_eq_one_of_valuation_eq_one v h
    have hM : M = 1 := by dsimp [M,projectiveNormFactor]; simp [hunit]
    change a (1-u) = 1 at ht₁
    simp [hM,hs,ht₁,he,hunit]

theorem chart_minor_value (v : FinitePrime K) (c : MarkedChart) {u w : K}
    (hu : u ≠ 0 ∧ u ≠ 1) (hw : w ≠ 0 ∧ w ≠ 1)
    (hc : markedChart v u = c) (hd : markedChart v w = c) :
    let a := (FinitePlace.mk v).val
    a (u-w)/(projectiveNormFactor a u*projectiveNormFactor a w) =
      a (chartCoordinate c u-chartCoordinate c w) := by
  have h₁ := (chart_norm_factors v c hu hc).2.2.2.2
  have h₂ := (chart_norm_factors v c hw hd).2.2.2.2
  dsimp only
  rw [h₁,h₂]
  let a := (FinitePlace.mk v).val
  cases c with
  | zero => simp [chartCoordinate]
  | other => simp [chartCoordinate]
  | one =>
    simp [chartCoordinate]
    change a (u-w) = a (w-u)
    rw [show w-u = -(u-w) by ring,a.map_neg]
  | infinity =>
    simp only [ite_true,chartCoordinate]
    change a (u-w)/(a u*a w) = a (u⁻¹-w⁻¹)
    rw [show u⁻¹-w⁻¹ = -(u-w)/(u*w) by field_simp [hu.1,hw.1]; ring,
      map_div₀,map_mul,a.map_neg]

variable {n : ℕ} [NeZero n]

theorem chart_markedRatio_eq (v : FinitePrime K) (c : MarkedChart) (x : Fin n → K)
    (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1 ∧ markedChart v (x i) = c) :
    localMarkedRatio (FinitePlace.mk v).val x = ⨆ i, FinitePlace.mk v (chartCoordinate c (x i)) := by
  let a := (FinitePlace.mk v).val
  let t (i : Fin n) := chartCoordinate c (x i)
  have h₀ (i : Fin n) := (chart_norm_factors v c ⟨(hx i).1,(hx i).2.1⟩ (hx i).2.2).1
  have hinf (i : Fin n) := (chart_norm_factors v c ⟨(hx i).1,(hx i).2.1⟩ (hx i).2.2).2.1
  have h₁ (i : Fin n) := (chart_norm_factors v c ⟨(hx i).1,(hx i).2.1⟩ (hx i).2.2).2.2.1
  unfold localMarkedRatio localLineRatio
  change (⨆ i, a (x i)/projectiveNormFactor a (x i)) *
    (⨆ i, a 1/projectiveNormFactor a (x i)) *
    (⨆ i, a (x i-1)/projectiveNormFactor a (x i)) = ⨆ i, a (t i)
  simp only [map_one]
  have h₀' (i : Fin n) : a (x i)/projectiveNormFactor a (x i) = (if c = .zero then a (t i) else 1) := h₀ i
  have hInf' (i : Fin n) : 1/projectiveNormFactor a (x i) = (if c = .infinity then a (t i) else 1) := hinf i
  have h₁' (i : Fin n) : a (x i-1)/projectiveNormFactor a (x i) = (if c = .one then a (t i) else 1) := h₁ i
  simp_rw [h₀',hInf',h₁']
  cases c <;> simp
  have he (i : Fin n) : a (t i) = 1 := (chart_norm_factors v .other ⟨(hx i).1,(hx i).2.1⟩ (hx i).2.2).2.2.2.1 rfl
  simp [he]

omit [NeZero n] in
theorem chart_minorRatio_eq (v : FinitePrime K) (c : MarkedChart) (x : Fin n → K)
    (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1 ∧ markedChart v (x i) = c) :
    localMinorRatio (FinitePlace.mk v).val x =
      ⨆ ij : Fin n × Fin n, FinitePlace.mk v (chartCoordinate c (x ij.1)-chartCoordinate c (x ij.2)) := by
  unfold localMinorRatio
  apply congrArg iSup
  funext ij
  exact chart_minor_value v c ⟨(hx ij.1).1,(hx ij.1).2.1⟩ ⟨(hx ij.2).1,(hx ij.2).2.1⟩
    (hx ij.1).2.2 (hx ij.2).2.2

theorem chart_exceptionalFactor_eq (v : FinitePrime K) (c : MarkedChart) (x : Fin n → K)
    (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1 ∧ markedChart v (x i) = c)
    (hne : ∃ i j, x i ≠ x j) (k : ℕ)
    (hk : ∀ i, k ≤ integralOrder v (chartCoordinate c (x i)))
    (hke : ∃ i, integralOrder v (chartCoordinate c (x i)) = k) :
    ∃ i j, let d := FinitePlace.mk v (chartCoordinate c (x i)-chartCoordinate c (x j))
      0 < d ∧ localExceptionalFactor (FinitePlace.mk v).val x = primeNorm v ^ (-(k:ℤ))/d := by
  let t (i : Fin n) := chartCoordinate c (x i)
  have hv (i : Fin n) : v.valuation K (t i) = WithZero.exp (-(integralOrder v (t i):ℤ)) := by
    have h := markedChart_coordinate v ⟨(hx i).1,(hx i).2.1⟩
    rw [(hx i).2.2] at h
    exact valuation_eq_integralOrder v h.1 h.2.1
  have hn (i : Fin n) : FinitePlace.mk v (t i) = primeNorm v ^ (-(integralOrder v (t i):ℤ)) := by
    have h := markedChart_coordinate v ⟨(hx i).1,(hx i).2.1⟩
    rw [(hx i).2.2] at h
    have ht : t i ≠ 0 := h.1
    have he := hv i
    rw [valuation_eq_exp_coeffOrder v ht] at he
    rw [finitePlace_eq_zpow v ht,WithZero.exp_injective he]
  have hM : (⨆ i, FinitePlace.mk v (t i)) = primeNorm v ^ (-(k:ℤ)) := by
    apply le_antisymm
    · apply ciSup_le
      intro i
      rw [hn]
      exact zpow_le_zpow_right₀ (primeNorm_one_le v) (neg_le_neg (by exact_mod_cast hk i))
    · obtain ⟨i,hi⟩ := hke
      have h := le_ciSup (Finite.bddAbove_range (fun i => FinitePlace.mk v (t i))) i
      rwa [hn,show integralOrder v (t i) = k from hi] at h
  obtain ⟨ij,hij⟩ := Finite.exists_max (fun ij : Fin n × Fin n => FinitePlace.mk v (t ij.1-t ij.2))
  have hmax : (⨆ ij : Fin n × Fin n, FinitePlace.mk v (t ij.1-t ij.2)) =
      FinitePlace.mk v (t ij.1-t ij.2) :=
    le_antisymm (ciSup_le hij) (le_ciSup (Finite.bddAbove_range (fun ij : Fin n × Fin n => FinitePlace.mk v (t ij.1-t ij.2))) ij)
  refine ⟨ij.1,ij.2,?_⟩
  have hd : 0 < FinitePlace.mk v (t ij.1-t ij.2) := by
    obtain ⟨i,j,h⟩ := hne
    exact (FinitePlace.pos_iff.mpr (sub_ne_zero.mpr (fun e => h (chartCoordinate_injective c e)))).trans_le (hij (i,j))
  refine ⟨hd,?_⟩
  rw [localExceptionalFactor,chart_markedRatio_eq v c x hx,chart_minorRatio_eq v c x hx,hM,hmax]

end SelmerRank
