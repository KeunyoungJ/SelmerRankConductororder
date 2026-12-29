import SelmerRank.HigherWeilSource
import SelmerRank.HigherWeilIntegral
import SelmerRank.HigherWeilMarkedIntegral
import SelmerRank.HigherWeilWindows

/-! The determinant window on GL of rank n+1. The marked-vector
unfolding gives an equality of nonnegative measures and the Euler
factor cancels the sum over first-coordinate ideals. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open MeasureTheory NumberField
open scoped Classical MatrixGroups NumberField ENNReal
namespace SelmerRank.HigherWeilUnfold
open HigherWeilClasses HigherWeilMarked HigherWeilFinite HigherWeilWindows
open CubicWeilArch (archGauge)
open CubicWeilUnfold (window covol scalar classMass)
open CubicWeilFinite (first norm_pos)
open QuarticPoint (WeilPGL2Input)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def resultMass (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  ENNReal.ofReal (covol K ^ (2*n+1)) * markedWeight K (n+1) * mass K n 1

theorem dst_sum [NeZero n] {B : Set (Coordinates (n+1) K)} (hB : MeasurableSet B) :
    (∑' b : Dst n K, ∫⁻ G in dst b, test B (target b) (e₁ K) G ∂archGauge K (n+1)) =
      resultMass K n * volume B := by
  rw [ENNReal.tsum_prod']
  simp_rw [slice_integral _ hB]
  have hsum (J : IntegralContent K) :
      (∑' p : Q n K, ENNReal.ofReal (covol K ^ (2*n+1)) *
        ENNReal.ofReal (CubicWeilFinite.norm (first J) ^ (n+1)) * volume B * archGauge K n
          (D p ∩ window (A p) (CubicWeilFinite.norm (first J)))) =
        ENNReal.ofReal (covol K ^ (2*n+1)) * ENNReal.ofReal (CubicWeilFinite.norm (first J) ^ (n+1)) *
          volume B * mass K n 1 := by
    rw [ENNReal.tsum_mul_left]
    exact congrArg (_ * ·) (mass_shift n (Nat.pos_of_ne_zero (NeZero.ne n)) _ (norm_pos _))
  simp_rw [hsum]
  unfold resultMass markedWeight
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
  ac_rfl

theorem recurrence (hn : 2 ≤ n) (h : mass K n 1 ≠ ⊤) :
    mass K (n+1) 1 = resultMass K n := by
  let : NeZero n := ⟨by omega⟩
  have hf : resultMass K n ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (weight_finite (by omega))) h
  apply source_mass _ hf
  intro B hB
  rw [unfold_marked (test B) (test_measurable hB)
    (fun I J g z G h _ => test_invariant B I J g z G h)]
  exact dst_sum hB

theorem step (hn : 2 ≤ n) (h : mass K n 1 ≠ ⊤) :
    ENNReal.ofReal (localProduct K (n+1)) * mass K (n+1) 1 =
      scalar K ^ (2*n+1) * (ENNReal.ofReal (localProduct K n) * mass K n 1) := by
  have hp : ENNReal.ofReal (covol K ^ (2*n+1)) = scalar K ^ (2*n+1) :=
    ENNReal.ofReal_pow integerLattice_covolume_pos.le _
  rw [recurrence hn h,resultMass,hp,←mul_assoc,mul_left_comm _ (scalar K ^ _),
    finite_cancel hn,mul_assoc]

theorem mass_finite (hn : 2 ≤ n) (h : ENNReal.ofReal (localProduct K n) * mass K n 1 ≠ ⊤) :
    mass K n 1 ≠ ⊤ := by
  intro he
  rw [he,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (product hn).2).ne'] at h
  exact h rfl

theorem rank_four (hW : WeilPGL2Input K) :
    ENNReal.ofReal (localProduct K 4) * mass K 4 1 = classMass K * scalar K ^ 15 := by
  have h : ENNReal.ofReal (localProduct K 3) * mass K 3 1 = classMass K * scalar K ^ 8 := mass_three hW
  have hf := mass_finite (n:=3) (by decide) (h.trans_ne (ENNReal.mul_ne_top
    CubicWeilUnfold.classMass_finite (ENNReal.pow_ne_top CubicWeilUnfold.scalar_finite)))
  rw [step (n:=3) (by decide) hf,h,
    mul_left_comm,←pow_add]

theorem rank_five (hW : WeilPGL2Input K) :
    ENNReal.ofReal (localProduct K 5) * mass K 5 1 = classMass K * scalar K ^ 24 := by
  have h := rank_four hW
  have hf := mass_finite (n:=4) (by decide) (h.trans_ne (ENNReal.mul_ne_top
    CubicWeilUnfold.classMass_finite (ENNReal.pow_ne_top CubicWeilUnfold.scalar_finite)))
  rw [step (n:=4) (by decide) hf,h,mul_left_comm,←pow_add]

end SelmerRank.HigherWeilUnfold
