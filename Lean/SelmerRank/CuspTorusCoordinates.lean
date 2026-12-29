import SelmerRank.CuspTailIntegral
import SelmerRank.CuspDownsetBound

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators

namespace SelmerRank

/-- The logarithmic simple-root coordinates with the same indexing as
the verified representation weight tables. -/
def cuspLogCoordinates {r : ℕ} (s : Fin r → ℝ) (k : ℕ) : ℝ :=
  if h : k<r then Real.log (s ⟨k,h⟩) else 0

theorem cuspLogCoordinates_nonneg {r : ℕ} (s : Fin r → ℝ) (hs : ∀ i, 1≤s i) :
    ∀ k ∈ Finset.range r, 0≤cuspLogCoordinates s k := by
  intro k hk
  rw [cuspLogCoordinates,dite_eq_left (Finset.mem_range.mp hk)]
  exact Real.log_nonneg (hs _)

theorem cuspLogCoordinates_sum {r : ℕ} (s : Fin r → ℝ) :
    ∑ k ∈ Finset.range r, cuspLogCoordinates s k = ∑ i : Fin r, Real.log (s i) := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [cuspLogCoordinates,i.isLt]

theorem cuspLogCoordinates_max {r : ℕ} (hr : 0<r) (s : Fin r → ℝ) :
    ∃ k ∈ Finset.range r, ∀ j ∈ Finset.range r, cuspLogCoordinates s j≤cuspLogCoordinates s k := by
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (Finset.range r) (cuspLogCoordinates s)
    (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hr))
  exact ⟨k,hk,hmax⟩

def cuspLogHaarFactor {r : ℕ} (s : Fin r → ℝ) :=
  Real.exp (-(∑ k ∈ Finset.range r, cuspLogCoordinates s k))

theorem cuspLogHaarFactor_pos {r : ℕ} (s : Fin r → ℝ) : 0<cuspLogHaarFactor s := Real.exp_pos _

theorem cuspLogDensity_eq {r : ℕ} (a : ℝ) (s : Fin r → ℝ) (hs : ∀ i, 0<s i) :
    Real.exp (-(a*(∑ k ∈ Finset.range r, cuspLogCoordinates s k)))*cuspLogHaarFactor s =
      cuspTorusDensity r a s := by
  unfold cuspLogHaarFactor cuspTorusDensity
  rw [← Real.exp_add,cuspLogCoordinates_sum]
  rw [show -(a*∑ i : Fin r, Real.log (s i)) + -(∑ i : Fin r, Real.log (s i)) =
    (-1-a)*(∑ i : Fin r, Real.log (s i)) by ring]
  rw [Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.rpow_def_of_pos (hs i),mul_comm]

/-- The exact product of nonzero-coordinate volume bounds multiplied
by the positive-root Haar factor and the logarithmic Jacobian. -/
def cuspBoxDensity (D : CuspData) (r scale : ℕ) (s : Fin r → ℝ) (t c : ℝ) : ℝ :=
  Real.exp ((∑ i ∈ D.coords \ forcedZeroSet D r scale (cuspLogCoordinates s) t c,
    (t+logWeight r scale (cuspLogCoordinates s) (D.weights.getD i []))) -
    ∑ j ∈ Finset.range D.roots.length, logWeight r scale (cuspLogCoordinates s) (D.roots.getD j [])) *
    cuspLogHaarFactor s

theorem cuspBoxDensity_nonneg (D : CuspData) (r scale : ℕ) (s : Fin r → ℝ) (t c : ℝ) :
    0≤cuspBoxDensity D r scale s t c :=
  mul_nonneg (Real.exp_pos _).le (cuspLogHaarFactor_pos s).le

theorem cuspBoxDensity_empty_bound {D : CuspData} {r scale : ℕ}
    (hD : D.TorusCompatible r scale) (hscale : 0<scale)
    (s : Fin r → ℝ) (hs : ∀ i, 1≤s i) (t c : ℝ)
    (hempty : forcedZeroSet D r scale (cuspLogCoordinates s) t c=∅) :
    cuspBoxDensity D r scale s t c ≤ Real.exp ((D.coords.card:ℝ)*t)*cuspTorusDensity r 1 s := by
  unfold cuspBoxDensity
  rw [hempty,Finset.sdiff_empty]
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (cuspLogNoZero_bound hD hscale _ (cuspLogCoordinates_nonneg s hs) t)) (cuspLogHaarFactor_pos s).le).trans_eq ?_
  rw [sub_eq_add_neg,Real.exp_add,mul_assoc,
    ← cuspLogDensity_eq 1 s (fun i=>zero_lt_one.trans_le (hs i)),one_mul]

theorem cuspBoxDensity_nonempty_bound {D : CuspData} {r scale : ℕ}
    (hr : 0<r) (hscale : 0<scale) (hD : D.TorusCompatible r scale)
    (assign : ∀ U, D.DownClosed U → (∀ b ∈ D.forbidden, ¬ b ⊆ U) →
      ∀ j ∈ D.simple, ∃ f, D.Assignment U j f)
    (s : Fin r → ℝ) (hs : ∀ i, 1≤s i) (t c : ℝ) (hc : c≤0)
    (hne : (forcedZeroSet D r scale (cuspLogCoordinates s) t c).Nonempty)
    (hgood : ∀ b ∈ D.forbidden, ¬ b ⊆ forcedZeroSet D r scale (cuspLogCoordinates s) t c) :
    cuspBoxDensity D r scale s t c ≤
      Real.exp ((D.coords.card:ℝ)*(t-c)-t/10)*cuspTorusDensity r (1/(2*(r:ℝ))) s := by
  obtain ⟨k,hk,hmax⟩ := cuspLogCoordinates_max hr s
  have h := cuspForcedZero_bound_of_assignment hr hscale hD assign _
    (cuspLogCoordinates_nonneg s hs) k hk hmax t c hc hne hgood
  unfold cuspBoxDensity
  refine (mul_le_mul_of_nonneg_right h (cuspLogHaarFactor_pos s).le).trans_eq ?_
  rw [sub_eq_add_neg,Real.exp_add,mul_assoc,
    ← cuspLogDensity_eq (1/(2*(r:ℝ))) s (fun i=>zero_lt_one.trans_le (hs i))]
  congr 2
  ring

end SelmerRank
