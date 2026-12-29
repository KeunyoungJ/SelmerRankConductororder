import SelmerRank.QuarticFirstOrder
import Mathlib.Algebra.DualNumber

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix TrivSqZeroExt
open scoped Classical DualNumber

namespace SelmerRank

variable {F : Type} [Field F]

/-- A quartic with coefficients in the dual numbers, with its two
components specifying the base point and first-order direction. -/
def quarticDual (f h : BinaryQuartic F) : BinaryQuartic F[ε] :=
  ⟨⟨f.a₀,h.a₀⟩,⟨f.a₁,h.a₁⟩,⟨f.a₂,h.a₂⟩,⟨f.a₃,h.a₃⟩,⟨f.a₄,h.a₄⟩⟩

theorem quarticDual_disc_snd (f h : BinaryQuartic F) :
    (quarticDual f h).discInvariant.snd=dotProduct f.gradientDisc h.coeffs := by
  simp [quarticDual,BinaryQuartic.discInvariant,BinaryQuartic.gradientDisc,BinaryQuartic.gradientI,
    BinaryQuartic.gradientJ,BinaryQuartic.I,BinaryQuartic.J,BinaryQuartic.coeffs,
    dotProduct,Fin.sum_univ_succ,TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_pow,
    TrivSqZeroExt.fst_pow,nsmul_eq_mul,smul_eq_mul]
  simp only [show (2:F[ε]).fst=(2:F) from rfl,
    show (2:F[ε]).snd=(0:F) from rfl,
    show (3:F[ε]).fst=(3:F) from rfl,
    show (3:F[ε]).snd=(0:F) from rfl,
    show (4:F[ε]).fst=(4:F) from rfl,
    show (4:F[ε]).snd=(0:F) from rfl,
    show (9:F[ε]).fst=(9:F) from rfl,
    show (9:F[ε]).snd=(0:F) from rfl,
    show (12:F[ε]).fst=(12:F) from rfl,
    show (12:F[ε]).snd=(0:F) from rfl,
    show (27:F[ε]).fst=(27:F) from rfl,
    show (27:F[ε]).snd=(0:F) from rfl,
    show (72:F[ε]).fst=(72:F) from rfl,
    show (72:F[ε]).snd=(0:F) from rfl]
  ring

def quarticDualTransform (q : BinaryQuartic F[ε]) (g : Matrix (Fin 2) (Fin 2) F) :
    BinaryQuartic F[ε] :=
  (q.substitute (inl (g 0 0)) (inl (g 0 1)) (inl (g 1 0)) (inl (g 1 1))).scaleCoeffs
    (inl (g.det⁻¹^2))

theorem quarticDual_transform (f h : BinaryQuartic F) (g : Matrix (Fin 2) (Fin 2) F) :
    quarticDualTransform (quarticDual f h) g=quarticDual (f.transform g) (h.transform g) := by
  unfold quarticDualTransform quarticDual BinaryQuartic.transform BinaryQuartic.substitute BinaryQuartic.scaleCoeffs
  congr 1 <;> apply TrivSqZeroExt.ext <;>
    simp only [fst_mk,snd_mk,fst_inl,snd_inl,fst_mul,DualNumber.snd_mul,fst_add,snd_add,
      fst_pow,snd_pow,nsmul_eq_mul,smul_eq_mul] <;>
      (try simp only [show (2:F[ε]).fst=(2:F) from rfl,
      show (2:F[ε]).snd=(0:F) from rfl,
      show (3:F[ε]).fst=(3:F) from rfl,
      show (3:F[ε]).snd=(0:F) from rfl,
      show (4:F[ε]).fst=(4:F) from rfl,
      show (4:F[ε]).snd=(0:F) from rfl,
      show (6:F[ε]).fst=(6:F) from rfl,
      show (6:F[ε]).snd=(0:F) from rfl]) <;> ring

theorem quarticDualTransform_disc (q : BinaryQuartic F[ε]) (g : Matrix (Fin 2) (Fin 2) F)
    (hg : g.det≠0) : (quarticDualTransform q g).discInvariant=q.discInvariant := by
  have hm : inl (g 0 0 : F) * inl (g 1 1 : F) - inl (g 0 1 : F) * inl (g 1 0 : F) =
      (inl g.det : F[ε]) := by
    rw [Matrix.det_fin_two]
    ext <;> simp
  have he (n : ℕ) : (inl (g.det⁻¹^2) : F[ε])^n*(inl g.det)^(2*n)=1 := by
    change (inlHom F F (g.det⁻¹^2))^n*(inlHom F F g.det)^(2*n)=1
    rw [← map_pow,← map_pow,← map_mul,← pow_mul,← mul_pow,inv_mul_cancel₀ hg,one_pow,map_one]
  unfold quarticDualTransform BinaryQuartic.discInvariant
  rw [quartic_I_scale,quartic_J_scale,BinaryQuartic.substitute_I,BinaryQuartic.substitute_J,hm]
  rw [← mul_assoc,← mul_assoc,he 2,he 3,one_mul,one_mul]

/-- The differential of the discriminant is the same after transporting
both the quartic and a direction by an invertible matrix. -/
theorem BinaryQuartic.gradientDisc_transform_direction (f h : BinaryQuartic F)
    (g : Matrix (Fin 2) (Fin 2) F) (hg : g.det≠0) :
    dotProduct (f.transform g).gradientDisc (h.transform g).coeffs =
      dotProduct f.gradientDisc h.coeffs := by
  rw [← quarticDual_disc_snd,← quarticDual_transform,quarticDualTransform_disc _ _ hg,quarticDual_disc_snd]

/-- Substitution composition as a polynomial identity, valid over
every field including characteristic 2 and 3. -/
theorem BinaryQuartic.transform_mul_all (f : BinaryQuartic F) (g h : Matrix (Fin 2) (Fin 2) F) :
    (f.transform g).transform h=f.transform (g*h) := by
  unfold BinaryQuartic.transform BinaryQuartic.substitute BinaryQuartic.scaleCoeffs
  rw [Matrix.det_mul,_root_.mul_inv_rev]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  congr 1 <;> ring

theorem BinaryQuartic.transform_one_all (f : BinaryQuartic F) : f.transform 1=f := by
  cases f
  simp [BinaryQuartic.transform,BinaryQuartic.substitute,BinaryQuartic.scaleCoeffs,
    show (0:Fin 2)≠1 by decide,show (1:Fin 2)≠0 by decide]

/-- Smoothness of discriminant reduction is invariant under the
actual projective linear action. -/
theorem BinaryQuartic.gradientDisc_nonzero_transform_iff (f : BinaryQuartic F)
    (g : Matrix (Fin 2) (Fin 2) F) (hg : g.det≠0) :
    (∃ i, (f.transform g).gradientDisc i≠0) ↔ ∃ i, f.gradientDisc i≠0 := by
  have hi : g⁻¹.det≠0 := by rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero hg
  have hvanish (q : BinaryQuartic F) (A : Matrix (Fin 2) (Fin 2) F)
      (hA : A.det≠0) (h : ∀ i, q.gradientDisc i=0) :
      ∀ i, (q.transform A).gradientDisc i=0 := by
    intro i
    let p := BinaryQuartic.ofCoeffs (Pi.single i (1:F))
    let z := p.transform A⁻¹
    have hz : z.transform A=p := by
      rw [BinaryQuartic.transform_mul_all,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),
        BinaryQuartic.transform_one_all]
    have he := q.gradientDisc_transform_direction z A hA
    rw [hz,BinaryQuartic.coeffs_ofCoeffs] at he
    simp only [dotProduct,h,zero_mul,Finset.sum_const_zero] at he
    simpa [dotProduct,Pi.single_apply] using he
  constructor
  · intro h
    by_contra! hn
    obtain ⟨i,hi⟩ := h
    exact hi (hvanish f g hg hn i)
  · intro h
    by_contra! hn
    have he : (f.transform g).transform g⁻¹=f := by
      rw [BinaryQuartic.transform_mul_all,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),
        BinaryQuartic.transform_one_all]
    obtain ⟨i,hi'⟩ := h
    exact hi' (he ▸ hvanish (f.transform g) g⁻¹ hi hn i)

end SelmerRank
