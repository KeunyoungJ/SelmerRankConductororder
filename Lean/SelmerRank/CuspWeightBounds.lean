import SelmerRank.CuspCoordinatePacking
import SelmerRank.QuarticLocalDenominator

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
noncomputable section
open scoped Classical BigOperators

namespace SelmerRank

/-- The binary quartic weight system for the determinant-twisted
GL2 action, ordered from x^4 to y^4 with increasing weights. -/
def cuspData2 : CuspData where
  weights := [[-2],[-1],[0],[1],[2]]
  roots := [[1]]
  simple := [0]
  forbidden := [{0}]
  maxima := [∅]

theorem cuspTorus2 : cuspData2.TorusCompatible 1 1 := by decide

/-- The only downset of binary quartic weights avoiding a rational
root forced by the first coefficient is the empty set. -/
theorem cuspData2_good_empty (U : Finset ℕ) (hd : cuspData2.DownClosed U)
    (hgood : ∀ b ∈ cuspData2.forbidden, ¬ b ⊆ U) : U=∅ := by
  have h₀ : ∀ i ∈ cuspData2.coords, 0 ∈ cuspData2.lower i := by decide
  by_contra he
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have h := hd.2 i hi (h₀ i (hd.1 hi))
  exact hgood {0} (by decide) (Finset.singleton_subset_iff.mpr h)

theorem cuspAssignment2 (U : Finset ℕ) (hd : cuspData2.DownClosed U)
    (hgood : ∀ b ∈ cuspData2.forbidden, ¬ b ⊆ U) (j : ℕ) (_hj : j ∈ cuspData2.simple) :
    ∃ f, cuspData2.Assignment U j f := by
  rw [cuspData2_good_empty U hd hgood]
  refine ⟨fun _ => 0,?_⟩
  simp [CuspData.Assignment]

def CuspData.WeightBound (D : CuspData) (r scale M : ℕ) : Prop :=
  ∀ i ∈ D.coords, ∑ k ∈ Finset.range r, |(D.weights.getD i []).getD k 0|≤(M*scale:ℕ)

instance (D : CuspData) (r scale M : ℕ) : Decidable (D.WeightBound r scale M) := by
  unfold CuspData.WeightBound
  infer_instance

theorem cuspWeight2 : cuspData2.WeightBound 1 1 5 := by decide
theorem cuspWeight3 : cuspData3.WeightBound 2 3 5 := by decide
theorem cuspWeight4 : cuspData4.WeightBound 4 4 5 := by decide
theorem cuspWeight5 : cuspData5.WeightBound 8 5 5 := by decide

theorem CuspData.logWeight_abs_le {D : CuspData} {r scale M : ℕ}
    (hD : D.WeightBound r scale M) (hscale : 0<scale)
    (x : ℕ → ℝ) (B : ℝ) (hx : ∀ k ∈ Finset.range r, |x k|≤B)
    (hB : 0≤B) (i : ℕ) (hi : i ∈ D.coords) :
    |logWeight r scale x (D.weights.getD i [])|≤(M:ℝ)*B := by
  have hs : (0:ℝ)<scale := by exact_mod_cast hscale
  unfold logWeight
  rw [abs_div,abs_of_pos hs]
  apply (div_le_iff₀ hs).mpr
  calc
    _ ≤ ∑ k ∈ Finset.range r, |((D.weights.getD i []).getD k 0:ℝ)*x k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range r, |((D.weights.getD i []).getD k 0:ℝ)| * B := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx k hk) (abs_nonneg _)
    _ = (∑ k ∈ Finset.range r, |((D.weights.getD i []).getD k 0:ℝ)|)*B := by rw [Finset.sum_mul]
    _ ≤ _ := by
      have h : ∑ k ∈ Finset.range r, |((D.weights.getD i []).getD k 0:ℝ)|≤(M:ℝ)*scale := by
        exact_mod_cast hD i hi
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right h hB

/-- Explicit thickness of every interior representation coordinate,
using the concrete l1 weight bound and the chosen cusp exponent. -/
theorem cuspInterior_side_bound {D : CuspData} {r scale M : ℕ}
    (hD : D.WeightBound r scale M) (hscale : 0<scale)
    (s : Fin r → ℝ) (ε ρ Z e : ℝ) (hZ : 1≤Z) (he : 0<e)
    (hε : 0≤ε) (hsmall : (M:ℝ)*ε≤1/2) (hρ : (M:ℝ)*ε≤e*ρ/2)
    (hs : ∀ i, 1≤s i ∧ s i≤Z^(ε/e)) (i : ℕ) (hi : i ∈ D.coords) :
    Z^(1/(2*e)) ≤ Real.exp (Real.log Z/e+logWeight r scale (cuspLogCoordinates s) (D.weights.getD i [])) ∧
      Real.exp (Real.log Z/e+logWeight r scale (cuspLogCoordinates s) (D.weights.getD i []))≤Z^(1/e+ρ/2) := by
  let t := Real.log Z/e
  have ht : 0≤t := div_nonneg (Real.log_nonneg hZ) he.le
  have hZ₀ : 0<Z := zero_lt_one.trans_le hZ
  have hx (k : ℕ) (hk : k ∈ Finset.range r) : |cuspLogCoordinates s k|≤ε*t := by
    rw [abs_of_nonneg (cuspLogCoordinates_nonneg s (fun i => (hs i).1) k hk)]
    rw [cuspLogCoordinates,dite_eq_left (Finset.mem_range.mp hk)]
    have hlog := Real.strictMonoOn_log.monotoneOn (show s ⟨k,Finset.mem_range.mp hk⟩ ∈ Set.Ioi 0 from zero_lt_one.trans_le (hs _).1)
      (show Z^(ε/e) ∈ Set.Ioi 0 from Real.rpow_pos_of_pos hZ₀ _) (hs _).2
    rw [Real.log_rpow hZ₀] at hlog
    dsimp [t]
    convert hlog using 1
    ring
  have habs := D.logWeight_abs_le hD hscale (cuspLogCoordinates s) (ε*t) hx (mul_nonneg hε ht) i hi
  have hlo : -(M:ℝ)*(ε*t)≤logWeight r scale (cuspLogCoordinates s) (D.weights.getD i []) :=
    by simpa only [neg_mul] using (abs_le.mp habs).1
  have hhi := (abs_le.mp habs).2
  rw [Real.rpow_def_of_pos hZ₀,Real.rpow_def_of_pos hZ₀]
  constructor
  · apply Real.exp_le_exp.mpr
    change Real.log Z*(1/(2*e))≤t+_
    have h : Real.log Z*(1/(2*e))=t/2 := by dsimp [t]; ring
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_right hsmall ht]
  · apply Real.exp_le_exp.mpr
    change t+_≤Real.log Z*(1/e+ρ/2)
    have h : Real.log Z*(1/e+ρ/2)=t+(e*ρ/2)*t := by dsimp [t]; field_simp
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_right hρ ht]

end SelmerRank
