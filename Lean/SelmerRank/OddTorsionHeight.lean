import SelmerRank.OddTorsionPolynomials
import Mathlib.Tactic.ComputeDegree
import Mathlib.RingTheory.Polynomial.IntegralNormalization

set_option autoImplicit false
noncomputable section
open Polynomial NumberField NumberField.mixedEmbedding
open scoped Classical NumberField Topology

namespace SelmerRank

variable {R : Type} [CommRing R] [CharZero R]

theorem torsionF3_leading (A B : R) :
    (torsionF3 (C A) (C B) (X:R[X])).natDegree = 4 ∧
      (torsionF3 (C A) (C B) (X:R[X])).leadingCoeff = 3 := by
  unfold torsionF3
  have hd : (3*(X:R[X])^4+6*C A*X^2+12*C B*X-(C A)^2).natDegree = 4 := by compute_degree!
  refine ⟨hd,?_⟩
  rw [leadingCoeff,hd]
  compute_degree!

theorem torsionF5_leading (A B : R) :
    (torsionF5 (C A) (C B) (X:R[X])).natDegree = 12 ∧
      (torsionF5 (C A) (C B) (X:R[X])).leadingCoeff = 5 := by
  unfold torsionF5 torsionF2 torsionF3
  have hd : (torsionF5 (C A) (C B) (X:R[X])).natDegree = 12 := by unfold torsionF5 torsionF2 torsionF3; compute_degree!
  refine ⟨hd,?_⟩
  change (torsionF5 (C A) (C B) (X:R[X])).leadingCoeff = _
  rw [leadingCoeff,hd]
  unfold torsionF5 torsionF2 torsionF3
  compute_degree!

theorem torsionF5_B_leading (A x : R) :
    (torsionF5 (C A) (X:R[X]) (C x)).natDegree = 4 ∧
      (torsionF5 (C A) (X:R[X]) (C x)).leadingCoeff = -256 := by
  unfold torsionF5 torsionF2 torsionF3
  have hd : (torsionF5 (C A) (X:R[X]) (C x)).natDegree = 4 := by unfold torsionF5 torsionF2 torsionF3; compute_degree!
  refine ⟨hd,?_⟩
  change (torsionF5 (C A) (X:R[X]) (C x)).leadingCoeff = _
  rw [leadingCoeff,hd]
  unfold torsionF5 torsionF2 torsionF3
  compute_degree!

def oddTorsionForm {R : Type} [CommRing R] (m : ℕ) (A B x : R) : R :=
  if m=3 then torsionF3 A B x else torsionF5 A B x

theorem oddTorsionForm_scale {R : Type} [CommRing R] (m : ℕ) (u A B x : R) :
    oddTorsionForm m (u^4*A) (u^6*B) (u^2*x) =
      u^(if m=3 then 8 else 24)*oddTorsionForm m A B x := by
  unfold oddTorsionForm
  split <;> simp [*,torsionF3_scale,torsionF5_scale]

theorem oddTorsionForm_weighted_scale {R : Type} [CommRing R] (m : ℕ) (u A B x : R) :
    oddTorsionForm m (u^2*A) (u^3*B) (u*x) =
      u^(if m=3 then 4 else 12)*oddTorsionForm m A B x := by
  unfold oddTorsionForm
  split <;> simp only [torsionF3,torsionF5,torsionF2] <;> ring

theorem oddTorsionForm_continuous (m : ℕ) :
    Continuous (fun z : ℂ × ℂ => oddTorsionForm m z.1 z.2 1) := by
  unfold oddTorsionForm
  split <;> simp only [torsionF3,torsionF5,torsionF2] <;> fun_prop

theorem oddTorsionForm_norm_bound (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A B x : ℂ, ∀ Q : ℝ, 0 < Q → ‖A‖ ≤ Q^2 → ‖B‖ ≤ Q^3 →
      oddTorsionForm m A B x = 0 → ‖x‖ ≤ C*Q := by
  let f := fun z : ℂ × ℂ => oddTorsionForm m z.1 z.2 1
  have hf : f 0 ≠ 0 := by dsimp [f,oddTorsionForm]; split <;> norm_num [torsionF3,torsionF5,torsionF2]
  have ho : IsOpen {z : ℂ × ℂ | f z ≠ 0} :=
    (isClosed_singleton.preimage (oddTorsionForm_continuous m)).isOpen_compl
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho 0 hf
  let C := max 1 (2/ε)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C,hC,fun A B x Q hQ hA hB hr => ?_⟩
  by_contra! hbad
  have hx : 0 < ‖x‖ := (mul_pos (zero_lt_one.trans_le hC) hQ).trans hbad
  have hx0 : x ≠ 0 := norm_pos_iff.mp hx
  have hratio : Q/‖x‖ < 1 := (div_lt_one hx).mpr ((le_mul_of_one_le_left hQ.le hC).trans_lt hbad)
  have hratio' : Q/‖x‖ < ε := by
    apply (div_lt_iff₀ hx).mpr
    have hh : (2/ε)*Q ≤ C*Q := mul_le_mul_of_nonneg_right (le_max_right _ _) hQ.le
    have he := hh.trans_lt hbad
    rw [div_mul_eq_mul_div,div_lt_iff₀ hε] at he
    linarith
  have hq0 : 0 ≤ Q/‖x‖ := by positivity
  have hm : (A/x^2,B/x^3) ∈ Metric.ball (0:ℂ × ℂ) ε := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,norm_div,norm_pow,norm_div,norm_pow]
    constructor
    · calc
        _ ≤ Q^2/‖x‖^2 := div_le_div_of_nonneg_right hA (by positivity)
        _ = (Q/‖x‖)^2 := (div_pow ..).symm
        _ ≤ Q/‖x‖ := by nlinarith [mul_nonneg hq0 (show 0 ≤ 1-Q/‖x‖ by linarith)]
        _ < ε := hratio'
    · calc
        _ ≤ Q^3/‖x‖^3 := div_le_div_of_nonneg_right hB (by positivity)
        _ = (Q/‖x‖)^3 := (div_pow ..).symm
        _ ≤ Q/‖x‖ := by nlinarith [mul_nonneg (sq_nonneg (Q/‖x‖)) (show 0 ≤ 1-Q/‖x‖ by linarith),mul_nonneg hq0 (show 0 ≤ 1-Q/‖x‖ by linarith)]
        _ < ε := hratio'
  have hn := hball hm
  change oddTorsionForm m (A/x^2) (B/x^3) 1 ≠ 0 at hn
  have hh := oddTorsionForm_weighted_scale m x⁻¹ A B x
  rw [inv_mul_cancel₀ hx0,hr,mul_zero,inv_pow,inv_pow,← div_eq_inv_mul,← div_eq_inv_mul] at hh
  exact hn hh

variable {K : Type} [Field K] [NumberField K]

theorem oddTorsionForm_arch_bound (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A B x : K, ∀ Q : ℝ, 0 < Q →
      ‖mixedEmbedding K A‖ ≤ Q^2 → ‖mixedEmbedding K B‖ ≤ Q^3 →
      oddTorsionForm m A B x=0 → ‖mixedEmbedding K x‖ ≤ C*Q := by
  obtain ⟨C,hC,h⟩ := oddTorsionForm_norm_bound m
  refine ⟨C,hC,fun A B x Q hQ hA hB hx => ?_⟩
  rw [norm_eq_sup'_normAtPlace]
  apply Finset.sup'_le
  intro v _
  rw [normAtPlace_apply]
  have hA' : v A ≤ Q^2 := by
    rw [← normAtPlace_apply]
    exact (by rw [norm_eq_sup'_normAtPlace]; exact Finset.le_sup' (fun w : InfinitePlace K => normAtPlace w (mixedEmbedding K A)) (Finset.mem_univ v) :
      normAtPlace v (mixedEmbedding K A) ≤ ‖mixedEmbedding K A‖).trans hA
  have hB' : v B ≤ Q^3 := by
    rw [← normAtPlace_apply]
    exact (by rw [norm_eq_sup'_normAtPlace]; exact Finset.le_sup' (fun w : InfinitePlace K => normAtPlace w (mixedEmbedding K B)) (Finset.mem_univ v) :
      normAtPlace v (mixedEmbedding K B) ≤ ‖mixedEmbedding K B‖).trans hB
  rw [← InfinitePlace.norm_embedding_eq] at hA' hB' ⊢
  apply h _ _ _ Q hQ hA' hB'
  unfold oddTorsionForm at hx ⊢
  split at hx <;> simp_all only [ite_true,ite_false]
  all_goals simpa only [torsionF3,torsionF5,torsionF2,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg v.embedding hx

end SelmerRank
