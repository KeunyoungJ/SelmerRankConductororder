import SelmerRank.Targets
import Mathlib.Tactic
set_option autoImplicit false

noncomputable section
open Filter
open scoped Topology BigOperators

namespace SelmerRank

def parity (n : ℕ) : ℝ := (n % 2 : ℕ)
def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0

theorem parity_cases (n : ℕ) : parity n = 0 ∨ parity n = 1 := by
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h <;> simp [parity, h]

theorem ind_bounds (p : Prop) : 0 ≤ ind p ∧ ind p ≤ 1 := by
  classical
  by_cases h : p <;> simp [ind, h]

private theorem pow25_lower (j : ℕ) : 1 + 24 * (j : ℝ) ≤ (25 : ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ]
    have hj : 0 ≤ (j : ℝ) := by positivity
    linarith

private theorem pow5_linear (n : ℕ) : 20 * (n : ℝ) ≤ (5 : ℝ)^n + 15 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst n
      norm_num
    · have hpow : (5 : ℝ) ≤ 5^n := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) h
      rw [pow_succ, Nat.cast_succ]
      linarith

private theorem pow5_three (n : ℕ) (hn : 3 ≤ n) : 20 * (n : ℝ) ≤ (5 : ℝ)^n - 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hpow : (5 : ℝ) ≤ 5^(3+j) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (show 1 ≤ 3+j by omega)
    rw [Nat.add_succ, pow_succ, Nat.cast_succ]
    linarith [ih (by omega)]

theorem fiveBounds (n : ℕ) (s : ℝ) (hs : (5 : ℝ)^n ≤ s) :
    12 * ((n : ℝ) - parity n) ≤ s - (1 + 4 * parity n) ∧
    24 * ind (2 ≤ n) ≤ s - (1 + 4 * parity n) ∧
    20 * (n : ℝ) ≤ s + 15 ∧
    24 * ind (2 ≤ n) ≤ s - 1 ∧
    120 * (parity n - ind (n = 1)) ≤ s - (1 + 4 * parity n) := by
  classical
  let j := n / 2
  let e := n % 2
  have hn : n = e + 2*j := by unfold e j; omega
  have he : e = 0 ∨ e = 1 := by unfold e; omega
  have hp : (5 : ℝ)^n = 5^e * 25^j := by
    conv_lhs => rw [hn]
    rw [pow_add, pow_mul]
    norm_num
  have hnR : (n : ℝ) = (e : ℝ) + 2*(j : ℝ) := by exact_mod_cast hn
  have hj := pow25_lower j
  have hj0 : 0 ≤ (j : ℝ) := by positivity
  have hlin := pow5_linear n
  have hbase : 1 ≤ (5 : ℝ)^n := one_le_pow₀ (by norm_num)
  have h2 : 2 ≤ n → (25 : ℝ) ≤ 5^n := fun h => by
    convert pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) h using 1
    norm_num
  have hI : 2 ≤ n → 1 ≤ (j : ℝ) := fun h => by
    exact_mod_cast (show 1 ≤ j by unfold j; omega)
  rcases he with he | he
  all_goals
    have heR : parity n = (e : ℝ) := rfl
    rw [he] at hp hn hnR heR
    norm_num at hp hnR heR
    rw [hp] at hs
    rw [heR]
    by_cases h : 2 ≤ n
    · have hJ := hI h
      have hN : n ≠ 1 := by omega
      simp [ind, h, hN]
      constructor <;> try linarith
      constructor <;> try linarith
      constructor <;> try linarith
      constructor <;> try linarith
    · have hN : n = 0 ∨ n = 1 := by omega
      rcases hN with hN | hN
      all_goals
        simp [ind, hN] at ⊢
        try omega
        all_goals
          have hval : (5 : ℝ)^n ≤ s := by rw [hp]; exact hs
          rw [hN] at hval
          norm_num at hval
          repeat' first | constructor | linarith

private theorem diff_pow_mono (m : ℕ) :
    (4 : ℝ)^m - 2^m ≤ 4^(m+1) - 2^(m+1) := by
  have h : (2 : ℝ)^m ≤ 4^m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hz : 0 ≤ (4 : ℝ)^m := by positivity
  rw [pow_succ, pow_succ]
  linarith

private theorem diff_pow_le {a b : ℕ} (h : a ≤ b) :
    (4 : ℝ)^a - 2^a ≤ 4^b - 2^b :=
  (monotone_nat_of_le_succ diff_pow_mono) h

theorem mixedBounds (r m : ℕ) (s D : ℝ) (hr : r ≤ m)
    (hs : (5 : ℝ)^r ≤ s) (hD : (4 : ℝ)^m - 2^m ≤ D) :
    (r : ℝ) ≤ (s-1)/20 + D/15 + 2*parity m/3 ∧
    12 * ind (2 ≤ m) ≤ D - 2*parity m := by
  classical
  have hd0 : 0 ≤ D := by
    have hh := diff_pow_le (Nat.zero_le m)
    norm_num at hh
    linarith
  have hs1 : 1 ≤ s := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5)).trans hs
  have hd2 (hm : 2 ≤ m) : 12 ≤ D := by
    have hh := diff_pow_le hm
    norm_num at hh
    linarith
  have hd3 (hm : 3 ≤ m) : 56 ≤ D := by
    have hh := diff_pow_le hm
    norm_num at hh
    linarith
  have hp := parity_cases m
  constructor
  · rcases r with _ | r
    · norm_num
      rcases hp with hp | hp <;> rw [hp] <;> linarith
    · rcases r with _ | r
      · norm_num at hs ⊢
        by_cases h : m = 1
        · subst m
          norm_num [parity] at *
          linarith
        · have hh := hd2 (by omega)
          rcases hp with hp | hp <;> rw [hp] <;> linarith
      · rcases r with _ | r
        · norm_num at hs ⊢
          have hh := hd2 (by omega)
          rcases hp with hp | hp <;> rw [hp] <;> linarith
        · have hh := pow5_three (r+1+1+1) (by omega)
          rcases hp with hp | hp <;> rw [hp] <;> push_cast at * <;> linarith
  · rcases m with _ | m
    · norm_num [parity, ind] at *
      linarith
    · rcases m with _ | m
      · norm_num [parity, ind] at *
        linarith
      · rcases m with _ | m
        · norm_num [parity, ind] at *
          linarith
        · have hh := hd3 (by omega)
          have hm : 2 ≤ m+1+1+1 := by omega
          simp [ind, hm]
          rcases hp with hp | hp <;> rw [hp] <;> linarith

end SelmerRank

namespace SelmerRank

section FiniteMean

variable {ι : Type} (S : Finset ι)

def mean (f : ι → ℝ) : ℝ := (∑ x ∈ S, f x) / S.card

theorem mean_mono {f g : ι → ℝ} (h : ∀ x ∈ S, f x ≤ g x) :
    mean S f ≤ mean S g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (by positivity)

@[simp] theorem mean_add (f g : ι → ℝ) :
    mean S (fun x => f x + g x) = mean S f + mean S g := by
  simp [mean, Finset.sum_add_distrib, add_div]

@[simp] theorem mean_sub (f g : ι → ℝ) :
    mean S (fun x => f x - g x) = mean S f - mean S g := by
  simp [mean, Finset.sum_sub_distrib, sub_div]

@[simp] theorem mean_mul (a : ℝ) (f : ι → ℝ) :
    mean S (fun x => a * f x) = a * mean S f := by
  unfold mean
  rw [← Finset.mul_sum, mul_div_assoc]

@[simp] theorem mean_div (a : ℝ) (f : ι → ℝ) :
    mean S (fun x => f x / a) = mean S f / a := by
  simp only [div_eq_mul_inv, mul_comm _ a⁻¹, mean_mul]

@[simp] theorem mean_const (h : S.Nonempty) (a : ℝ) :
    mean S (fun _ => a) = a := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr h)
  simp [mean, nsmul_eq_mul, mul_comm _ a, hn]

variable {S}
variable (r n : ι → ℕ) (s D W : ι → ℝ)
variable (hne : S.Nonempty) (hw : ∀ x ∈ S, 0 ≤ W x ∧ W x ≤ 1)
variable (hpar : mean S (fun x => W x * parity (n x)) = mean S W / 2)

include hne hw hpar in
theorem finiteFiveRankZero
    (hr : ∀ x ∈ S, r x ≤ n x) (hs : ∀ x ∈ S, (5 : ℝ)^(n x) ≤ s x) :
    mean S (fun x => (r x : ℝ)) ≤
      (mean S s - mean S (fun x => W x * s x) + 15*(1-mean S W))/20 +
          mean S W/2 + (mean S (fun x => W x * s x)-3*mean S W)/12 ∧
    mean S (fun x => ind (r x = 0)) ≥
      mean S W/2 - (mean S (fun x => W x * s x)-3*mean S W)/24 := by
  constructor
  · have hh := mean_mono S (f := fun x => (r x : ℝ))
      (g := fun x => (s x+15)/20 - (W x*s x+15*W x)/20 +
        W x*parity (n x) + (W x*s x-W x-4*(W x*parity (n x)))/12) (by
        intro x hx
        obtain ⟨hW, hW'⟩ := hw x hx
        have hR : (r x : ℝ) ≤ n x := by exact_mod_cast hr x hx
        obtain ⟨h1, _, h3, _, _⟩ := fiveBounds (n x) (s x) (hs x hx)
        have hA := mul_nonneg hW (show 0 ≤ (s x - (1+4*parity (n x)))/12 +
          parity (n x) - r x by linarith)
        have hB := mul_nonneg (sub_nonneg.mpr hW') (show 0 ≤ (s x+15)/20-r x by linarith)
        nlinarith)
    simp only [mean_add, mean_sub, mean_div, mean_mul, mean_const S hne, hpar] at hh
    -- 15 * W is recognized by mean_mul.
    linarith
  · have hh := mean_mono S (f := fun x => W x-W x*parity (n x)-
          (W x*s x-W x-4*(W x*parity (n x)))/24)
      (g := fun x => ind (r x = 0)) (by
        intro x hx
        obtain ⟨hW,hW'⟩ := hw x hx
        obtain ⟨_,h2,_,_,_⟩ := fiveBounds (n x) (s x) (hs x hx)
        have hI : 1-parity (n x)-ind (2 ≤ n x) ≤ ind (r x = 0) := by
          have hR := hr x hx
          rcases Nat.eq_zero_or_pos (r x) with h | h
          · have hP := parity_cases (n x)
            have hJ := ind_bounds (2 ≤ n x)
            rw [show ind (r x = 0) = 1 by simp [ind,h]]
            rcases hP with hP | hP <;> linarith
          · by_cases hn : 2 ≤ n x
            · have hP := parity_cases (n x)
              simp [ind,hn, h.ne'] 
              rcases hP with hP | hP <;> linarith
            · have hn' : n x = 1 := by omega
              simp [parity, ind, hn', h.ne']
        have hh1 := mul_nonneg hW (show 0 ≤ ind (r x = 0) -
            (1 - parity (n x) - (s x - (1+4*parity (n x)))/24) by linarith)
        have hh2 := mul_nonneg (sub_nonneg.mpr hW') (ind_bounds (r x = 0)).1
        nlinarith)
    simp only [mean_sub, mean_div, mean_mul, hpar] at hh
    linarith

include hne hw hpar in
theorem finiteRankDensities (hrn : r = n) (hs : ∀ x ∈ S, (5 : ℝ)^(n x) ≤ s x) :
    mean S (fun x => ind (r x ≤ 1)) ≥ 1-(mean S s-1-2*mean S W)/24 ∧
    mean S (fun x => ind (r x = 1)) ≥ mean S W/2-
      (mean S (fun x => W x*s x)-3*mean S W)/120 := by
  subst r
  constructor
  · have hh := mean_mono S (f := fun x => 1-(s x-1-4*(W x*parity (n x)))/24)
      (g := fun x => ind (n x ≤ 1)) (by
        intro x hx
        obtain ⟨hw0,hw1⟩ := hw x hx
        obtain ⟨_,h2,_,h4,_⟩ := fiveBounds (n x) (s x) (hs x hx)
        have h₁ := mul_nonneg hw0 (show 0 ≤ s x-(1+4*parity (n x))-24*ind (2 ≤ n x) by linarith)
        have h₂ := mul_nonneg (sub_nonneg.mpr hw1) (show 0 ≤ s x-1-24*ind (2 ≤ n x) by linarith)
        by_cases h : 2 ≤ n x
        · have h' : ¬ n x ≤ 1 := by omega
          simp [ind,h,h'] at h₁ h₂ ⊢
          nlinarith
        · have h' : n x ≤ 1 := by omega
          simp [ind,h,h'] at h₁ h₂ ⊢
          nlinarith)
    simp only [mean_sub, mean_div, mean_mul, mean_const S hne, hpar] at hh
    linarith
  · have hh := mean_mono S (f := fun x => W x*parity (n x) -
        (W x*s x-W x-4*(W x*parity (n x)))/120) (g := fun x => ind (n x = 1)) (by
        intro x hx
        obtain ⟨hw0, hw1⟩ := hw x hx
        obtain ⟨_,_,_,_,h5⟩ := fiveBounds (n x) (s x) (hs x hx)
        have h₁ := mul_nonneg hw0 (show 0 ≤ ind (n x = 1) -
          (parity (n x)-(s x-(1+4*parity (n x)))/120) by linarith)
        have h₂ := mul_nonneg (sub_nonneg.mpr hw1) (ind_bounds (n x = 1)).1
        nlinarith)
    simp only [mean_sub, mean_div, mean_mul, hpar] at hh
    linarith

include hne hw hpar in
theorem finiteMixedRankZero (hr : ∀ x ∈ S, r x ≤ n x)
    (hs : ∀ x ∈ S, (5 : ℝ)^(r x) ≤ s x)
    (hD : ∀ x ∈ S, (4 : ℝ)^(n x)-2^(n x) ≤ D x) :
    mean S (fun x => (r x : ℝ)) ≤ (mean S s+15)/20+
      (mean S (fun x => W x*D x)-7*mean S W)/15 ∧
    mean S (fun x => ind (r x = 0)) ≥ mean S W/2-
      (mean S (fun x => W x*D x)-mean S W)/12 := by
  constructor
  · have hh := mean_mono S (f := fun x => (r x : ℝ))
      (g := fun x => (s x+15)/20+(W x*D x)/15+
        2*(W x*parity (n x))/3-4*W x/5) (by
        intro x hx
        obtain ⟨hw0,hw1⟩ := hw x hx
        obtain ⟨h1,_⟩ := mixedBounds (r x) (n x) (s x) (D x) (hr x hx) (hs x hx) (hD x hx)
        obtain ⟨_,_,h3,_,_⟩ := fiveBounds (r x) (s x) (hs x hx)
        have hA := mul_nonneg hw0 (show 0 ≤ (s x-1)/20+D x/15+2*parity (n x)/3-r x by linarith)
        have hB := mul_nonneg (sub_nonneg.mpr hw1) (show 0 ≤ (s x+15)/20-r x by linarith)
        nlinarith)
    simp only [mean_add, mean_sub, mean_div, mean_mul, mean_const S hne, hpar] at hh
    linarith
  · have hh := mean_mono S (f := fun x => W x-W x*parity (n x)-
          (W x*D x-2*(W x*parity (n x)))/12)
      (g := fun x => ind (r x = 0)) (by
        intro x hx
        obtain ⟨hw0,hw1⟩ := hw x hx
        obtain ⟨_,h2⟩ := mixedBounds (r x) (n x) (s x) (D x) (hr x hx) (hs x hx) (hD x hx)
        have hI : 1-parity (n x)-ind (2 ≤ n x) ≤ ind (r x = 0) := by
          have hR := hr x hx
          rcases Nat.eq_zero_or_pos (r x) with h | h
          · have hP := parity_cases (n x)
            have hJ := ind_bounds (2 ≤ n x)
            rw [show ind (r x = 0) = 1 by simp [ind,h]]
            rcases hP with hP | hP <;> linarith
          · by_cases hn : 2 ≤ n x
            · have hP := parity_cases (n x)
              simp [ind,hn,h.ne']
              rcases hP with hP | hP <;> linarith
            · have hn' : n x = 1 := by omega
              simp [parity,ind,hn',h.ne']
        have hA := mul_nonneg hw0 (show 0 ≤ ind (r x = 0)-
          (1-parity (n x)-(D x-2*parity (n x))/12) by linarith)
        have hB := mul_nonneg (sub_nonneg.mpr hw1) (ind_bounds (r x = 0)).1
        nlinarith)
    simp only [mean_sub, mean_div, mean_mul, hpar] at hh
    linarith

end FiniteMean

end SelmerRank
