import SelmerRank.CubicResidueHessian
import SelmerRank.CubicResidueRows
import Mathlib.FieldTheory.AlgebraicClosure

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)

/-- Fisher and Sills, Local solubility and height bounds for coverings of
elliptic curves, Math. Comp. 81 (2012), 1635–1662, Lemma 2.12(ii) on p.10
of the author's manuscript. Only the tame finite-field implication is used. -/
def FisherSillsCubicSmoothPoint (L : Type) [Field L] [Finite L] : Prop :=
  (2:L) ≠ 0 → (3:L) ≠ 0 → ∀ a : Fin 10 → L, a ≠ 0 →
    ¬cubicSplitLinear (algebraMap L (AlgebraicClosure L) ∘ a) → cubicSmoothPoint a

theorem cubicSplitLinear_hessian_descend (a : Fin 10 → F) (ha : a ≠ 0)
    (h : cubicSplitLinear (algebraMap F (AlgebraicClosure F) ∘ a)) :
    ∃ c : F, ternaryCubicHessianCoeffs a = fun i => c * a i := by
  let ψ := algebraMap F (AlgebraicClosure F)
  have hn : ∃ i, a i ≠ 0 := by
    by_contra! h0
    exact ha (funext h0)
  obtain ⟨i,hi⟩ := hn
  obtain ⟨c,hc⟩ := cubicSplitLinear_hessian (ψ ∘ a) h
  rw [Function.comp_def,ternaryCubicHessianCoeffs_map] at hc
  have hu : ψ (a i) ≠ 0 := (map_ne_zero_iff ψ ψ.injective).mpr hi
  refine ⟨ternaryCubicHessianCoeffs a i / a i,?_⟩
  funext j
  apply ψ.injective
  rw [map_mul,map_div₀,show ψ (ternaryCubicHessianCoeffs a j) = c * ψ (a j) from congrFun hc j,
    show ψ (ternaryCubicHessianCoeffs a i) = c * ψ (a i) from congrFun hc i,mul_div_cancel_right₀ _ hu]

theorem cubic_smooth_of_low_disc (hs : FisherSillsCubicSmoothPoint k) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (a : Fin 10 → A) (hd : ternaryCubicDiscriminant a ∉ localResidueIdeal v 2) :
    cubicSmoothPoint (φ ∘ a) := by
  have ha : φ ∘ a ≠ 0 := by
    intro hz
    apply hd
    apply cubic_disc_hessian_proportional v a 0
    rw [hz]
    funext i
    fin_cases i <;> simp [ternaryCubicHessianCoeffs]
  apply hs (tameResidue_two_ne_zero v hv) (tameResidue_three_ne_zero v hv) _ ha
  intro h
  obtain ⟨c,hc⟩ := cubicSplitLinear_hessian_descend _ ha h
  exact hd (cubic_disc_hessian_proportional v a c hc)

end SelmerRank
