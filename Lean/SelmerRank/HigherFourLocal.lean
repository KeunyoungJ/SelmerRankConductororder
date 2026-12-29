import SelmerRank.HigherQuadraticSeries

/-! Four determinant factors at a common prime. At least one of the
three extensions splits, and a split prime has trivial label. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord.QuadraticEuler
open CubicDeterminant
variable {G : Type} [CommGroup G] [Fintype G]

theorem order_two_factor (hG : Fintype.card G = 2) (h₂ : ∀ g : G, g^2 = 1)
    (g : G) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |(denominator g x).det| = if g = 1 then (1-x)^2 else 1-x^2 := by
  by_cases he : g = 1
  · rw [he,det_one_denominator,hG,abs_of_nonneg (sq_nonneg _),ite_eq_left rfl]
  rw [ite_eq_right he]
  have he' := det_denominator_square g (h₂ g) he
  rw [hG] at he'
  have h : 0 ≤ 1-x^2 := sub_nonneg.mpr (pow_le_one₀ hx hx')
  exact (sq_eq_sq₀ (abs_nonneg _) h).mp (by rw [sq_abs]; exact he' x)

theorem triple_factor (hG : Fintype.card G = 2) (h₂ : ∀ g : G, g^2 = 1)
    (a b : G) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |(denominator a x).det| * |(denominator b x).det| * |(denominator (a*b) x).det| ≤
      (1-x)^2 * (1-x^2)^2 := by
  have h : (1-x)^2 ≤ 1-x^2 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx')]
  have h' : 0 ≤ 1-x^2 := (sq_nonneg _).trans h
  rw [order_two_factor hG h₂ a x hx hx',order_two_factor hG h₂ b x hx hx',
    order_two_factor hG h₂ (a*b) x hx hx']
  by_cases ha : a = 1
  · subst a
    rw [one_mul,ite_eq_left rfl, mul_assoc,←sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by split <;> positivity)
      (by split <;> simp_all) _) (sq_nonneg _)
  by_cases hb : b = 1
  · subst b
    rw [mul_one,ite_eq_right ha,ite_eq_left rfl,mul_comm (1-x^2),mul_assoc,←sq]
  have he : a*b = 1 := by
    have hab : a = b := by
      by_contra hn
      have hcard : ({1,a,b} : Finset G).card ≤ Fintype.card G := Finset.card_le_univ _
      simp [Ne.symm ha,Ne.symm hb,hn,hG] at hcard
    rw [hab,←sq,h₂]
  rw [ite_eq_right ha,ite_eq_right hb,ite_eq_left he,←sq,mul_comm]


theorem four_factor (hG : Fintype.card G = 2) (h₂ : ∀ g : G, g^2 = 1)
    (a b d : G) (x c₁ c₂ c₃ : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h : (a = 1 ∧ c₁ = (1-x)^2 ∧ c₂ = 1-x^2 ∧ c₃ = 1-x^2) ∨
      (b = 1 ∧ c₂ = (1-x)^2 ∧ c₁ = 1-x^2 ∧ c₃ = 1-x^2) ∨
      (d = 1 ∧ c₃ = (1-x)^2 ∧ c₁ = 1-x^2 ∧ c₂ = 1-x^2) ∨
      (a = 1 ∧ b = 1 ∧ d = 1 ∧ c₁ = (1-x)^2 ∧ c₂ = (1-x)^2 ∧ c₃ = (1-x)^2)) :
    |(denominator a x).det| * |(denominator b x).det| * |(denominator d x).det| *
        |(denominator (a*b*d) x).det| ≤ (1-x)^2 * |c₁| * |c₂| * |c₃| := by
  have h' : 0 ≤ 1-x^2 := sub_nonneg.mpr (pow_le_one₀ hx hx')
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [one_mul,order_two_factor hG h₂ 1 x hx hx',ite_eq_left rfl,
      abs_of_nonneg h',abs_of_nonneg (sq_nonneg (1-x))]
    nlinarith [mul_le_mul_of_nonneg_left (triple_factor hG h₂ b d x hx hx') (sq_nonneg (1-x))]
  · rw [mul_one,order_two_factor hG h₂ 1 x hx hx',ite_eq_left rfl,
      abs_of_nonneg h',abs_of_nonneg (sq_nonneg (1-x))]
    nlinarith [mul_le_mul_of_nonneg_left (triple_factor hG h₂ a d x hx hx') (sq_nonneg (1-x))]
  · rw [mul_one,order_two_factor hG h₂ 1 x hx hx',ite_eq_left rfl,
      abs_of_nonneg h',abs_of_nonneg (sq_nonneg (1-x))]
    nlinarith [mul_le_mul_of_nonneg_left (triple_factor hG h₂ a b x hx hx') (sq_nonneg (1-x))]
  · simp [order_two_factor hG h₂ _ x hx hx',abs_of_nonneg (sq_nonneg (1-x))]


section Product
open Filter
open scoped Topology

variable {ι : Type} (D Z : Finset ι → ℝ) (a b : ι → ℝ)
  (hd : ∀ S, 0 ≤ D S) (hz : ∀ S, 0 ≤ Z S)
  (hD : ∀ S v, v ∉ S → D (insert v S) = a v * D S)
  (hZ : ∀ S v, v ∉ S → Z (insert v S) = b v * Z S)
  (h : ∀ v, a v ≤ b v) (hb : ∀ v, 0 ≤ b v)

include hd hz hD hZ h hb in
theorem four_finite_bound (S : Finset ι) : D S * Z ∅ ≤ D ∅ * Z S := by
  induction S using Finset.induction_on with
  | empty => exact le_rfl
  | @insert v S hv ih =>
    rw [hD S v hv,hZ S v hv,mul_assoc,mul_left_comm (D ∅)]
    exact mul_le_mul (h v) ih (mul_nonneg (hd _) (hz _)) (hb v)

end Product


open Filter
open scoped Topology

theorem four_euler_bound {ι : Type} (D Z : Finset ι → ℝ) (a b : ι → ℝ)
    (hd : ∀ S, 0 ≤ D S) (hz : ∀ S, 0 ≤ Z S)
    (hD : ∀ S v, v ∉ S → D (insert v S) = a v * D S)
    (hZ : ∀ S v, v ∉ S → Z (insert v S) = b v * Z S)
    (h : ∀ v, a v ≤ b v) (hb : ∀ v, 0 ≤ b v)
    (hD' : Tendsto D atTop (𝓝 1)) (hZ' : Tendsto Z atTop (𝓝 1)) :
    Z ∅ ≤ D ∅ := by
  have e := le_of_tendsto_of_tendsto' (hD'.mul_const (Z ∅)) (hZ'.const_mul (D ∅))
    (four_finite_bound D Z a b hd hz hD hZ h hb)
  simpa only [one_mul,mul_one] using e

theorem four_pole_contradiction (D Z : ℝ → ℝ) (C r : ℝ) (hr : 0 < r)
    (hZ : Tendsto (fun s => (s-1)^5 * Z s) (𝓝[>] 1) (𝓝 r))
    (hD : ∀ᶠ s in 𝓝[>] (1 : ℝ), (s-1)^4 * D s ≤ C)
    (h : ∀ᶠ s in 𝓝[>] (1 : ℝ), Z s ≤ D s) : False := by
  have ht : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) := by
    have he : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using he.sub_const 1
  apply hr.not_ge
  apply le_of_tendsto_of_tendsto hZ (show Tendsto (fun s : ℝ => (s-1)*C) (𝓝[>] 1) (𝓝 0) by
    simpa using ht.mul_const C)
  filter_upwards [hD,h,self_mem_nhdsWithin] with s h₁ h₂ (hs : 1 < s)
  have hd := (sub_pos.mpr hs).le
  calc
    _ ≤ (s-1)^5 * D s := mul_le_mul_of_nonneg_left h₂ (pow_nonneg hd _)
    _ = (s-1) * ((s-1)^4 * D s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hd

end SelmerRank.HigherRecord.QuadraticEuler
