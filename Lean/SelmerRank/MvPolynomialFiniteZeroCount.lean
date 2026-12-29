import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank

variable {F : Type} [Field F] [Fintype F]

/-- Integer form of Schwartz-Zippel for a full finite field. -/
theorem mvPolynomial_finite_zero_count (n : ℕ) (hn : 0<n) (P : MvPolynomial (Fin n) F)
    (hP : P≠0) :
    (Finset.univ.filter fun x : Fin n → F=>MvPolynomial.eval x P=0).card≤
      P.totalDegree*(Fintype.card F)^(n-1) := by
  let S := Finset.univ.filter fun x : Fin n → F=>MvPolynomial.eval x P=0
  let q := Fintype.card F
  have hq : (0:ℚ≥0)<q := by exact_mod_cast Fintype.card_pos (α:=F)
  have h := MvPolynomial.schwartz_zippel_totalDegree hP (Finset.univ : Finset F)
  rw [Fintype.piFinset_univ,Finset.card_univ] at h
  change (S.card:ℚ≥0)/q^n ≤ P.totalDegree/(q:ℚ≥0) at h
  have h' := (div_le_iff₀ (pow_pos hq n)).mp h
  have he : (q:ℚ≥0)^n=(q:ℚ≥0)*(q:ℚ≥0)^(n-1) := by
    rw [← pow_succ',show n-1+1=n by omega]
  rw [he,← mul_assoc,div_mul_cancel₀ _ hq.ne'] at h'
  exact_mod_cast h'

end SelmerRank
