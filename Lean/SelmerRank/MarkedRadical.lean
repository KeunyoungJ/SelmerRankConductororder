import SelmerRank.HeightComparison
import SelmerRank.AxisSeries

set_option autoImplicit false
noncomputable section
open Filter NumberField IsDedekindDomain
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def primeSetNorm (S : Finset (FinitePrime K)) : ℝ :=
  ∏ v ∈ S, primeNorm v

theorem primeSetNorm_one_le (S : Finset (FinitePrime K)) :
    1 ≤ primeSetNorm S := Finset.one_le_prod₀ fun v _ => primeNorm_one_le v

theorem primeSetNorm_pos (S : Finset (FinitePrime K)) : 0 < primeSetNorm S :=
  zero_lt_one.trans_le (primeSetNorm_one_le S)

theorem primeSetNorm_union_le (S T : Finset (FinitePrime K)) :
    primeSetNorm (S ∪ T) ≤ primeSetNorm S * primeSetNorm T := by
  have hd : Disjoint S (T \ S) := Finset.disjoint_sdiff
  rw [show S ∪ T = S ∪ (T \ S) by ext v; simp, primeSetNorm, Finset.prod_union hd]
  apply mul_le_mul_of_nonneg_left
  · exact Finset.prod_le_prod_of_subset_of_one_le₀ Finset.sdiff_subset
      (fun v _ => (primeNorm_pos v).le) (fun v _ _ => primeNorm_one_le v)
  · exact (primeSetNorm_pos S).le

/-- The finite places where u or 1-u fails to be a unit. -/
def markedRadicalSupport (u : K) : Finset (FinitePrime K) :=
  coeffSupport u ∪ coeffSupport (1-u)

def markedRadical (u : K) : ℝ := primeSetNorm (markedRadicalSupport u)

def exceptionalSupport (u : K) : Finset (FinitePrime K) :=
  markedRadicalSupport u ∪ wildPlaces K

def outsideTwistSupport (E : IsoClass K) : Finset (FinitePrime K) :=
  twistSupport E \ exceptionalSupport (markedRatio E)

theorem radical_one_le (u : K) : 1 ≤ markedRadical u := primeSetNorm_one_le _

theorem coeffSupport_norm_le {x : K} (hx : x ≠ 0) :
    primeSetNorm (coeffSupport x) ≤ Height.mulHeight₁ x ^ 2 := by
  calc
    _ ≤ ∏ v ∈ coeffSupport x, primeNorm v ^ (max (coeffOrder v x) 0 + max (-coeffOrder v x) 0) := by
      apply Finset.prod_le_prod₀ (fun v _ => (primeNorm_pos v).le)
      intro v hv
      have h := (mem_coeffSupport x v).mp hv
      have he : (1:ℤ) ≤ max (coeffOrder v x) 0 + max (-coeffOrder v x) 0 := by omega
      simpa using (zpow_le_zpow_right₀ (primeNorm_one_le v) he)
    _ = (∏ v ∈ coeffSupport x, primeNorm v ^ max (coeffOrder v x) 0) *
        (∏ v ∈ coeffSupport x, primeNorm v ^ max (-coeffOrder v x) 0) := by
      simp_rw [zpow_add₀ (primeNorm_pos _).ne', Finset.prod_mul_distrib]
    _ ≤ Height.mulHeight₁ x * Height.mulHeight₁ x := mul_le_mul
      (positive_product_le_height x hx _) (negative_product_le_height x hx _)
      (Finset.prod_nonneg fun v _ => zpow_nonneg (primeNorm_pos v).le _)
      (Height.mulHeight₁_nonneg _)
    _ = _ := by ring

theorem markedRadical_bound {u : K} (hu : u ≠ 0 ∧ u ≠ 1) :
    markedRadical u ≤ (2:ℝ)^(2 * Height.totalWeight K) * Height.mulHeight₁ u ^ 4 := by
  have hp := Height.mulHeight₁_nonneg u
  have hsub : Height.mulHeight₁ (1-u) ≤ (2:ℝ)^Height.totalWeight K * Height.mulHeight₁ u := by
    simpa only [Height.mulHeight₁_one, mul_one] using Height.mulHeight₁_sub_le (1:K) u
  have h₁ := coeffSupport_norm_le hu.1
  have h₂ := coeffSupport_norm_le (sub_ne_zero.mpr hu.2.symm)
  calc
    _ ≤ primeSetNorm (coeffSupport u) * primeSetNorm (coeffSupport (1-u)) :=
      primeSetNorm_union_le _ _
    _ ≤ Height.mulHeight₁ u ^ 2 * Height.mulHeight₁ (1-u) ^ 2 :=
      mul_le_mul h₁ h₂ (primeSetNorm_pos _).le (by positivity)
    _ ≤ Height.mulHeight₁ u ^ 2 * ((2:ℝ)^Height.totalWeight K * Height.mulHeight₁ u)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Height.mulHeight₁_nonneg _) hsub 2) (by positivity)
    _ = _ := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm (Height.totalWeight K) 2, pow_mul]
      ring

theorem primeSet_two_pow_card_bound {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset (FinitePrime K),
      (2:ℝ)^S.card ≤ C * primeSetNorm S ^ r := by
  let Y : ℕ := ⌈(2:ℝ)^(1/r)⌉₊
  let T := (smallPrimes_finite K Y).toFinset
  let C : ℝ := 2^T.card
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro S
  have hpow (v : FinitePrime K) (hv : v ∉ T) : (2:ℝ) ≤ primeNorm v ^ r := by
    have hh : ¬ v.asIdeal.absNorm ≤ Y := fun h => hv
      ((smallPrimes_finite K Y).mem_toFinset.mpr (Or.inr h))
    have hY : (2:ℝ)^(1/r) ≤ (Y:ℝ) := Nat.le_ceil _
    have hv' : (Y:ℝ) ≤ primeNorm v := by unfold primeNorm; exact_mod_cast (lt_of_not_ge hh).le
    have := Real.rpow_le_rpow (by positivity : 0 ≤ (2:ℝ)^(1/r)) (hY.trans hv') hr.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hr.ne',Real.rpow_one] at this
  have hd : Disjoint (S ∩ T) (S \ T) := Finset.disjoint_left.mpr fun v hv hw =>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mp hv).2
  have hcover : S ∩ T ∪ S \ T = S := by ext v; simp; tauto
  conv_lhs => rw [← hcover, Finset.card_union_of_disjoint hd, pow_add]
  have hleft : (2:ℝ)^(S ∩ T).card ≤ C :=
    pow_le_pow_right₀ (by norm_num) (Finset.card_le_card Finset.inter_subset_right)
  have hright : (2:ℝ)^(S \ T).card ≤ primeSetNorm S ^ r := by
    rw [← Finset.prod_const (s := S \ T), primeSetNorm, real_rpow_prod _ _
      (fun v _ => (primeNorm_pos v).le)]
    exact (Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun v hv => hpow v (Finset.mem_sdiff.mp hv).2)).trans
      (Finset.prod_le_prod_of_subset_of_one_le₀ Finset.sdiff_subset
        (fun v _ => Real.rpow_nonneg (primeNorm_pos v).le _)
        (fun v _ _ => Real.one_le_rpow (primeNorm_one_le v) hr.le))
  exact mul_le_mul hleft hright (by positivity) (by dsimp [C]; positivity)

theorem exceptionalSupport_card_bound {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : K, u ≠ 0 ∧ u ≠ 1 →
      (2:ℝ)^(exceptionalSupport u).card ≤ C * Height.mulHeight₁ u ^ ξ := by
  let D : ℝ := (2:ℝ)^(2 * Height.totalWeight K) * primeSetNorm (wildPlaces K)
  have hD : 0 < D := mul_pos (by positivity) (primeSetNorm_pos _)
  obtain ⟨C,hC,hbound⟩ := primeSet_two_pow_card_bound (K := K) (show 0 < ξ/4 by positivity)
  refine ⟨C*D^(ξ/4),mul_pos hC (Real.rpow_pos_of_pos hD _),?_⟩
  intro u hu
  have h := hbound (exceptionalSupport u)
  have hh : primeSetNorm (exceptionalSupport u) ≤ D * Height.mulHeight₁ u ^ 4 := by
    calc
      _ ≤ markedRadical u * primeSetNorm (wildPlaces K) := primeSetNorm_union_le _ _
      _ ≤ ((2:ℝ)^(2 * Height.totalWeight K) * Height.mulHeight₁ u ^ 4) *
          primeSetNorm (wildPlaces K) :=
        mul_le_mul_of_nonneg_right (markedRadical_bound hu) (primeSetNorm_pos _).le
      _ = _ := by dsimp [D]; ring
  refine h.trans ?_
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (primeSetNorm_pos _).le hh (by positivity)) hC.le).trans_eq
  rw [Real.mul_rpow hD.le (by positivity : 0 ≤ Height.mulHeight₁ u ^ 4),
    ← Real.rpow_natCast_mul (Height.mulHeight₁_nonneg _), show ((4:ℕ):ℝ)*(ξ/4) = ξ by push_cast; ring]
  ring

/-- The bound depends on ξ and K, while the fiber parameter u varies. -/
theorem marked_fiber_bound (hfin : SquareSelmerFiniteness K) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : K) (L : Finset (FinitePrime K)) (T : Finset (IsoClass K)),
      (∀ E ∈ T, regularClass E = true ∧ markedRatio E = u ∧ outsideTwistSupport E = L) →
      (T.card : ℝ) ≤ C * Height.mulHeight₁ u ^ ξ := by
  obtain ⟨C,hC,hb⟩ := exceptionalSupport_card_bound (K := K) hξ
  let A := Nat.card (selmerGroup (K := K) (S := (∅ : Set (FinitePrime K))) (n := 2))
  refine ⟨A*C,by positivity,?_⟩
  intro u L T hT
  rcases T.eq_empty_or_nonempty with he|⟨E,hE⟩
  · simp [he]
    positivity
  · have hu : u ≠ 0 ∧ u ≠ 1 := (hT E hE).2.1 ▸ markedRatio_regular E (hT E hE).1
    have hcard := regular_fiber_card_le hfin (exceptionalSupport u) T
      (fun F hF => (hT F hF).1) (fun F hF G hG => by
        refine ⟨(hT F hF).2.1.trans (hT G hG).2.1.symm,?_⟩
        have h₁ := (hT F hF).2.2
        have h₂ := (hT G hG).2.2
        unfold outsideTwistSupport at h₁ h₂
        rw [(hT F hF).2.1] at h₁
        rw [(hT G hG).2.1] at h₂
        exact h₁.trans h₂.symm)
    calc
      _ ≤ (A:ℝ)*2^(exceptionalSupport u).card := by exact_mod_cast hcard
      _ ≤ (A:ℝ)*(C * Height.mulHeight₁ u ^ ξ) := mul_le_mul_of_nonneg_left (hb u hu) (by positivity)
      _ = _ := by ring

end SelmerRank
