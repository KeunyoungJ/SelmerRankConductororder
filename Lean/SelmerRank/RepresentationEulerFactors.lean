import SelmerRank.LocalEulerProduct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

set_option autoImplicit false
noncomputable section
open scoped Classical NumberField Topology

namespace SelmerRank

/-- The normalized cardinal of a special linear factor at an unramified place. -/
def specialLinearFactor (q : ℝ) (r : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (r-1), (1 - 1/q^(i+2))

theorem specialLinearFactor_card {F : Type} [Field F] [Finite F] (r : ℕ)
    (hr : r=2 ∨ r=3 ∨ r=4 ∨ r=5) :
    (Nat.card (Matrix.SpecialLinearGroup (Fin r) F):ℝ) /
      (Nat.card F:ℝ)^(r^2-1) = specialLinearFactor (Nat.card F) r := by
  let : Fintype F := Fintype.ofFinite F
  let q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hNZ : (q:ℝ) ≠ 0 := (zero_lt_one.trans hq').ne'
  have hNZu : (q:ℝ)-1 ≠ 0 := (sub_pos.mpr hq').ne'
  have hr' : 0 < r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
  let : Nonempty (Fin r) := ⟨⟨0,hr'⟩⟩
  have hc := Matrix.card_SL_mul_card_units (n:=Fin r) (R:=F)
  rw [Nat.card_units,Matrix.card_GL_field,← Nat.card_eq_fintype_card] at hc
  change Nat.card (Matrix.SpecialLinearGroup (Fin r) F)*(q-1) =
    ∏ i : Fin r, (q^r-q^(i:ℕ)) at hc
  have ht (i : Fin r) : q^(i:ℕ) ≤ q^r :=
    Nat.pow_le_pow_right (by omega) i.isLt.le
  have he := congrArg (fun n : ℕ => (n:ℝ)) hc
  push_cast [Nat.cast_sub (show 1 ≤ q by omega),Nat.cast_sub (ht _)] at he
  change (Nat.card (Matrix.SpecialLinearGroup (Fin r) F):ℝ)*((q:ℝ)-1) =
    ∏ i : Fin r, ((q:ℝ)^r-(q:ℝ)^(i:ℕ)) at he
  have he' := (eq_div_iff hNZu).mpr he
  change (Nat.card (Matrix.SpecialLinearGroup (Fin r) F):ℝ) / (q:ℝ)^(r^2-1) =
    specialLinearFactor q r
  rw [he']
  rcases hr with rfl|rfl|rfl|rfl <;>
    simp [specialLinearFactor,Fin.prod_univ_succ,Finset.prod_range_succ] <;>
    field_simp [hNZ,hNZu]

/-- The factors for the four representations, with their semisimple
group ranks corresponding to the counting normalization. -/
def representationGoodFactor (q : ℝ) (m : ℕ) : ℝ :=
  match m with
  | 2 => specialLinearFactor q 2
  | 3 => specialLinearFactor q 3
  | 4 => specialLinearFactor q 2 * specialLinearFactor q 4
  | 5 => specialLinearFactor q 5 ^ 2
  | _ => 1

theorem specialLinearFactor_pos {q : ℝ} (hq : 1 < q) (r : ℕ) :
    0 < specialLinearFactor q r := by
  unfold specialLinearFactor
  apply Finset.prod_pos
  intro i _
  exact sub_pos.mpr ((div_lt_one (pow_pos (zero_lt_one.trans hq) _)).mpr
    (one_lt_pow₀ hq (by omega)))

theorem specialLinearFactor_le_one {q : ℝ} (hq : 1 < q) (r : ℕ) :
    specialLinearFactor q r ≤ 1 := by
  unfold specialLinearFactor
  apply Finset.prod_le_one₀
  · intro i _
    exact (sub_pos.mpr ((div_lt_one (pow_pos (zero_lt_one.trans hq) _)).mpr
      (one_lt_pow₀ hq (by omega)))).le
  · intro i _
    exact sub_le_self _ (by positivity)

theorem specialLinearFactor_deficit {q : ℝ} (hq : 1 < q) (r : ℕ) :
    1-specialLinearFactor q r ≤ (r-1:ℕ)/q^2 := by
  unfold specialLinearFactor
  generalize r-1 = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    let P := ∏ i ∈ Finset.range n, (1-1/q^(i+2))
    have hP : P ≤ 1 := by
      have he : specialLinearFactor q (n+1) = P := by simp [specialLinearFactor,P]
      exact he ▸ specialLinearFactor_le_one hq (n+1)
    have hi : 0 ≤ 1/q^(n+2) := by positivity
    have hle : 1/q^(n+2) ≤ 1/q^2 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ hq.le (by omega)
    change 1-P*(1-1/q^(n+2)) ≤ _
    change 1-P ≤ (n:ℝ)/q^2 at ih
    push_cast
    have h := mul_le_of_le_one_left hi hP
    rw [add_div]
    nlinarith only [ih,hle,h]

theorem representationGoodFactor_pos {q : ℝ} (hq : 1 < q) (m : ℕ) :
    0 < representationGoodFactor q m := by
  rcases m with _|_|_|_|_|_|m <;> simp [representationGoodFactor,specialLinearFactor_pos hq]

theorem representationGoodFactor_le_one {q : ℝ} (hq : 1 < q) (m : ℕ) :
    representationGoodFactor q m ≤ 1 := by
  have hP := specialLinearFactor_le_one hq
  have hp := fun r => (specialLinearFactor_pos hq r).le
  rcases m with _|_|_|_|_|_|m
  · rfl
  · rfl
  · exact hP 2
  · exact hP 3
  · exact (mul_le_mul_of_nonneg_right (hP 2) (hp 4)).trans (by rw [one_mul]; exact hP 4)
  · exact pow_le_one₀ (hp 5) (hP 5)
  · rfl

theorem representationGoodFactor_deficit {q : ℝ} (hq : 1 < q) (m : ℕ) :
    1-representationGoodFactor q m ≤ 8/q^2 := by
  have hD := specialLinearFactor_deficit hq
  have hP := specialLinearFactor_le_one hq
  have hp : ∀ r, 0 ≤ specialLinearFactor q r := fun r => (specialLinearFactor_pos hq r).le
  have h (r s : ℕ) :
      1-specialLinearFactor q r*specialLinearFactor q s ≤
        (1-specialLinearFactor q r)+(1-specialLinearFactor q s) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hP r)) (sub_nonneg.mpr (hP s))]
  rcases m with _|_|_|_|_|_|m
  · change 1-1 ≤ _
    rw [sub_self]
    positivity
  · change 1-1 ≤ _
    rw [sub_self]
    positivity
  · have hh := hD 2
    change 1-specialLinearFactor q 2 ≤ _
    refine hh.trans ?_
    gcongr
    norm_num
  · have hh := hD 3
    change 1-specialLinearFactor q 3 ≤ _
    refine hh.trans ?_
    gcongr
    norm_num
  · have hh := h 2 4
    have h₁ := hD 2
    have h₂ := hD 4
    change 1-specialLinearFactor q 2*specialLinearFactor q 4 ≤ _
    apply hh.trans ((add_le_add h₁ h₂).trans ?_)
    rw [← add_div]
    gcongr
    norm_num
  · have hh := h 5 5
    have h₁ := hD 5
    change 1-(specialLinearFactor q 5)^2 ≤ _
    rw [pow_two]
    apply hh.trans ((add_le_add h₁ h₁).trans ?_)
    rw [← add_div]
    norm_num
  · change 1-1 ≤ _
    rw [sub_self]
    positivity

theorem representationGoodFactor_product {K : Type} [Field K] [NumberField K] (m : ℕ) :
    HasProd (fun v : FinitePrime K => representationGoodFactor (primeNorm v) m)
      (∏' v : FinitePrime K, representationGoodFactor (primeNorm v) m) ∧
      0 < ∏' v : FinitePrime K, representationGoodFactor (primeNorm v) m := by
  let F := fun v : FinitePrime K => representationGoodFactor (primeNorm v) m
  have hp (v : FinitePrime K) : 0 < F v := representationGoodFactor_pos (primeNorm_gt_one v) m
  have hs : Summable (fun v => 1-F v) := by
    apply Summable.of_nonneg_of_le (fun v => sub_nonneg.mpr (representationGoodFactor_le_one (primeNorm_gt_one v) m))
      (fun v => representationGoodFactor_deficit (primeNorm_gt_one v) m)
    simpa [Real.rpow_ofNat,div_eq_mul_inv] using
      ((primeNorm_series (K:=K) (s:=2) (by norm_num)).mul_left 8)
  have hlog := Real.summable_log_one_add_of_summable hs.neg
  have hlog' : Summable (fun v => Real.log (F v)) := by
    apply hlog.congr
    intro v
    congr 1
    ring
  exact ⟨(Real.multipliable_of_summable_log hp hlog').hasProd,
    (Real.rexp_tsum_eq_tprod hp hlog') ▸ Real.exp_pos _⟩

end SelmerRank
