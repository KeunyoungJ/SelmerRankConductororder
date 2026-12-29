import SelmerRank.HigherPfaffianTraceMinor

/-! The ordered coefficient tensor of the polar quadrics and its symmetric part. The three exterior indices transform contravariantly to the two Hessian indices after contraction. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

def traceOrdered {R : Type} [CommRing R] (x : Fin 50 → R) (a b c r s : N) :=
  ∑ i, ∑ j, pfaffianDerivativeCoefficient x i a r * pfaffianCoordinateMatrices x b i j *
    pfaffianDerivativeCoefficient x j c s

def traceHessian {R : Type} [CommRing R] (x : Fin 50 → R) (a b c r s : N) :=
  traceOrdered x a b c r s + traceOrdered x a b c s r

def traceMatrix {R : Type} [CommRing R] (x : Fin 50 → R) : Matrix (N × N) (N × N) R :=
  Matrix.of fun u v =>
    traceContract (fun a b c => traceHessian x a b c u.2 v.1) (traceDelta u.1) (traceDelta v.2)

theorem trace_omega_expand (x : Fin 50 → F) (u : N → F) (a b c : N) :
    omegaValue x u a b c = ∑ r, ∑ s, traceOrdered x a b c r s * (u r * u s) := by
  simp only [traceOrdered,omegaValue,dotProduct,mulVec,polar_row,Finset.mul_sum,Finset.sum_mul]
  conv_lhs => rw [sum_four_reorder]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem trace_hessian_eval (x : Fin 50 → F) (a b c r s : N) :
    let e (i : N) : N → F := Pi.single i (1:F)
    traceHessian x a b c r s =
      omegaValue x (e r + e s) a b c - omegaValue x (e r) a b c - omegaValue x (e s) a b c := by
  intro e
  simp only [trace_omega_expand,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib,
    e,Pi.single_apply]
  simp
  unfold traceHessian
  ring


variable [CharZero F]

theorem trace_hessian_congruence (x : Fin 50 → F) (i j : N) (hij : i ≠ j) (t : F)
    (a b c r s : N) :
    traceHessian (pfaffianVectorTransform x 1 (transvection i j t)) a b c r s =
      traceHessian x a b c r s := by
  rw [trace_hessian_eval,trace_hessian_eval]
  simp only [congruence_omega x i j hij]

theorem trace_ordered_diagonal (x : Fin 50 → F) (h : N → F) (a b c r s : N) :
    traceOrdered (pfaffianVectorTransform x 1 (diagonal h)) a b c r s =
      (∏ i, h i)^2 * traceOrdered x a b c r s := by
  rw [←diagonal_one]
  simp only [traceOrdered,diagonal_entry,diagonal_polar,one_mul,mul_one,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_two]
  nth_rw 1 [←diagonal_complement h i]
  rw [←diagonal_complement h j]
  ring

theorem trace_hessian_right (x : Fin 50 → F) (h : M) (hh : h.det ≠ 0) (a b c r s : N) :
    traceHessian (pfaffianVectorTransform x 1 h) a b c r s = h.det^2 * traceHessian x a b c r s := by
  let P (H : M) := ∀ y : Fin 50 → F, traceHessian (pfaffianVectorTransform y 1 H) a b c r s =
      H.det^2 * traceHessian y a b c r s
  suffices P h from this x
  apply diagonal_transvection_induction_of_det_ne_zero P h hh
  · intro d _ y
    simp only [traceHessian,trace_ordered_diagonal,det_diagonal,mul_add]
  · intro t y
    rw [TransvectionStruct.toMatrix,trace_hessian_congruence y _ _ t.hij,det_transvection_of_ne _ _ t.hij,
      one_pow,one_mul]
  · intro A B _ _ hA hB y
    have he := hB (pfaffianVectorTransform y 1 A)
    rw [hA,pfaffianVectorTransform_mul,one_mul] at he
    rw [he,det_mul,mul_pow]
    ring

end SelmerRank.HigherRecord
