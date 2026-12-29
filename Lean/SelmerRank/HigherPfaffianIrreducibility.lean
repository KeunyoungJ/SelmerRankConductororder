import SelmerRank.HigherPfaffianFactorTorus
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.Funext

/-! Irreducibility over the rationals follows from the relative
discriminant identity. A factor has scalar degree divisible by both
20 and 30, so the degree-60 product has a constant factor. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open MvPolynomial
open scoped Classical
namespace SelmerRank.HigherSiegel

theorem factor_zero_degree (p : FactorPoly) (hp : p ≠ 0)
    (h : ∀ (x : Fin 50 → ℚ) (t : ℚ), pathEval p (fun i => t*x i) = pathEval p x * t^0) :
    IsUnit p := by
  let c := pathEval p (0 : Fin 50 → ℚ)
  have he : p = MvPolynomial.C c := by
    apply MvPolynomial.funext
    intro x
    have hh := h x 0
    simp only [zero_mul,pow_zero,mul_one] at hh
    rw [MvPolynomial.eval_C]
    change _ = pathEval p (fun _ => 0)
    rw [hh]
    unfold pathEval
    rw [show algebraMap ℚ ℚ = RingHom.id ℚ from Subsingleton.elim _ _,MvPolynomial.eval₂_id]
  have hc : c ≠ 0 := fun hz => hp (by rw [he,hz,map_zero])
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

theorem pfaffian_irreducible (hInv : FisherPfaffianRelativeInvariantInput) :
    FisherPfaffianDiscriminantInput := by
  constructor
  · intro hu
    have ht := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    have hD := (pfaffianDiscriminantPolynomial_homogeneous.map (Int.castRingHom ℚ)).totalDegree factor_nonzero
    rw [hD] at ht
    norm_num at ht
  · intro p q h
    have h := h.symm
    have hpq := h.trans_ne factor_nonzero
    obtain ⟨k,l,hkl,hr⟩ := factor_ray h
    have hk := factor_degree hInv h k (fun x t => (hr x t).1)
    have hl := factor_degree hInv (by rw [mul_comm]; exact h : q*p = _) l (fun x t => (hr x t).2)
    have he : k = 0 ∨ l = 0 := by omega
    rcases he with hk'|hl'
    · exact Or.inl (factor_zero_degree p (left_ne_zero_of_mul hpq) (by simpa [hk'] using
        (fun x t => (hr x t).1)))
    · exact Or.inr (factor_zero_degree q (right_ne_zero_of_mul hpq) (by simpa [hl'] using
        (fun x t => (hr x t).2)))

end SelmerRank.HigherSiegel
