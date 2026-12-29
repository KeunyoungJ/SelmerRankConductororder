import SelmerRank.SelmerLevels
import SelmerRank.RawIdealPacking
import Mathlib.Algebra.Polynomial.Monic

set_option autoImplicit false
noncomputable section
open WeierstrassCurve NumberField NumberField.mixedEmbedding Polynomial
open scoped Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem rationalTwoTorsion_has_root (p : Pair K) (P : (shortCurve p).toAffine.Point)
    (hP : P ≠ 0) (h2 : 2 • P = 0) : ∃ x : K, x^3+p.val.1*x+p.val.2 = 0 := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hxy =>
    have he : -(Affine.Point.some x y hxy : (shortCurve p).toAffine.Point) = .some x y hxy := by
      apply neg_eq_iff_add_eq_zero.mpr
      simpa [two_nsmul] using h2
    rw [Affine.Point.neg_some,Affine.Point.some.injEq] at he
    have hy : -y = y := by simpa [Affine.negY,shortCurve] using he.2
    have hy0 : y = 0 := by linear_combination -(1/2:K)*hy
    have hh := (Affine.equation_iff _ _).mp hxy.1
    simp [shortCurve,hy0] at hh
    exact ⟨x,hh.symm⟩

theorem noRationalTwoTorsion_of_no_root (p : Pair K)
    (h : ∀ x : K, x^3+p.val.1*x+p.val.2 ≠ 0) : NoRationalTwoTorsion (shortCurve p) := by
  intro P hP
  by_contra hp
  obtain ⟨x,hx⟩ := rationalTwoTorsion_has_root p P hp hP
  exact h x hx

omit [NumberField K] in
theorem cubicRoot_integral (A B : 𝓞 K) (x : K)
    (h : x^3+algebraMap (𝓞 K) K A*x+algebraMap (𝓞 K) K B = 0) :
    x ∈ ((1:Ideal (𝓞 K)):NFFractionalIdeal K) := by
  have hi : IsIntegral (𝓞 K) x := by
    refine ⟨X^3+(C A*X+C B),monic_X_pow_add ?_,?_⟩
    · apply lt_of_le_of_lt (degree_add_le _ _) _
      apply max_lt
      · exact (degree_mul_le _ _).trans_lt (by
          rw [degree_X]
          exact (add_le_add_left (degree_C_le (a:=A)) 1).trans_lt (by decide : (0:WithBot ℕ)+1 < 3))
      · exact degree_C_le.trans_lt (by decide)
    · simpa [map_add,map_mul,map_pow,add_assoc] using h
  obtain ⟨y,hy⟩ := (IsIntegralClosure.isIntegral_iff (A:=𝓞 K)).mp hi
  exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨y,by simp,hy⟩

theorem cubicRoot_norm_bound {F : Type} [NormedField F] (A B x : F) (R : ℝ)
    (hR : 0 ≤ R) (hA : ‖A‖ ≤ R^2) (hB : ‖B‖ ≤ R^3)
    (hx : x^3+A*x+B = 0) : ‖x‖ ≤ 2*R := by
  have h : ‖x‖^3 ≤ R^2*‖x‖+R^3 := by
    have hh : x^3 = -(A*x+B) := by linear_combination hx
    calc
      _ = ‖x^3‖ := (norm_pow _ _).symm
      _ = ‖A*x+B‖ := by rw [hh,norm_neg]
      _ ≤ ‖A*x‖+‖B‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul]; gcongr
  by_contra! hbad
  have hxp : 0 < ‖x‖ := by linarith
  have hR' : R ≤ ‖x‖/2 := by linarith
  have h2 := pow_le_pow_left₀ hR hR' 2
  have h3 := pow_le_pow_left₀ hR hR' 3
  nlinarith [mul_le_mul_of_nonneg_right h2 hxp.le, pow_pos hxp 3]

theorem cubicRoot_arch_bound (A B x : K) (R : ℝ) (hR : 0 ≤ R)
    (hA : ‖mixedEmbedding K A‖ ≤ R^2) (hB : ‖mixedEmbedding K B‖ ≤ R^3)
    (hx : x^3+A*x+B=0) : ‖mixedEmbedding K x‖ ≤ 2*R := by
  rw [norm_eq_sup'_normAtPlace]
  apply Finset.sup'_le
  intro v _
  rw [normAtPlace_apply]
  have hA' : v A ≤ R^2 := by
    rw [← normAtPlace_apply]
    exact (by rw [norm_eq_sup'_normAtPlace]; exact Finset.le_sup' (fun w : InfinitePlace K => normAtPlace w (mixedEmbedding K A)) (Finset.mem_univ v) :
      normAtPlace v (mixedEmbedding K A) ≤ ‖mixedEmbedding K A‖).trans hA
  have hB' : v B ≤ R^3 := by
    rw [← normAtPlace_apply]
    exact (by rw [norm_eq_sup'_normAtPlace]; exact Finset.le_sup' (fun w : InfinitePlace K => normAtPlace w (mixedEmbedding K B)) (Finset.mem_univ v) :
      normAtPlace v (mixedEmbedding K B) ≤ ‖mixedEmbedding K B‖).trans hB
  rw [← InfinitePlace.norm_embedding_eq] at hA' hB' ⊢
  apply cubicRoot_norm_bound (v.embedding A) (v.embedding B) _ R hR hA' hB'
  simpa only [map_add,map_mul,map_pow,map_zero] using congrArg v.embedding hx

end SelmerRank
