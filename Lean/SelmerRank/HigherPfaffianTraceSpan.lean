import SelmerRank.HigherPfaffianTraceTensor

/-! Changing the five linear forms acts on the contracted tensor in all five indices before alternating contraction. -/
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

variable [CharZero F]

theorem trace_span_entry (x : Fin 50 → F) (g : M) (a i j : N) :
    pfaffianCoordinateMatrices (pfaffianVectorTransform x g 1) a i j =
      ∑ l, g l a * pfaffianCoordinateMatrices x l i j := by
  rw [pfaffianVectorTransform_tensor,matrixSpanTransform,transpose_one,Matrix.one_mul,Matrix.mul_one]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem trace_span_ordered (x : Fin 50 → F) (g : M) (i a r : N) :
    pfaffianOrderedCoefficient (pfaffianVectorTransform x g 1) i a r =
      ∑ l, ∑ k, g l a * g k r * pfaffianOrderedCoefficient x i l k := by
  simp only [pfaffianOrderedCoefficient,trace_span_entry,Finset.sum_mul,Finset.mul_sum,
    ←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem trace_span_derivative (x : Fin 50 → F) (g : M) (i a r : N) :
    pfaffianDerivativeCoefficient (pfaffianVectorTransform x g 1) i a r =
      ∑ l, ∑ k, g l a * g k r * pfaffianDerivativeCoefficient x i l k := by
  simp only [pfaffianDerivativeCoefficient,trace_span_ordered,mul_add,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [mul_comm (g _ r) (g _ a)]


theorem trace_ordered_span (x : Fin 50 → F) (g : M) (a b c r s : N) :
    traceOrdered (pfaffianVectorTransform x g 1) a b c r s =
      ∑ k, ∑ p, g k r * g p s * traceTransform g (fun l m n => traceOrdered x l m n k p) a b c := by
  simp only [traceOrdered,traceTransform,trace_span_derivative,trace_span_entry,
    Finset.sum_mul,Finset.mul_sum]
  -- The two inner matrix indices are contracted after the five coordinate sums.
  conv_lhs =>
    arg 2; ext i; arg 2; ext j
    rw [Finset.sum_comm]
    arg 2; ext k; arg 2; ext l; arg 2; ext m
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext i; arg 2; ext j; arg 2; ext k
    rw [Finset.sum_comm]
    arg 2; ext l
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext i; arg 2; ext j; arg 2; ext k
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
    arg 2; ext k
    rw [Finset.sum_comm]
    arg 2; ext p
    rw [Finset.sum_comm]
    arg 2; ext l
    rw [Finset.sum_comm]
    arg 2; ext m
    rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext p; arg 2; ext k
    rw [Finset.sum_comm]
    arg 2; ext m
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem trace_hessian_span (x : Fin 50 → F) (g : M) (a b c r s : N) :
    traceHessian (pfaffianVectorTransform x g 1) a b c r s =
      ∑ k, ∑ p, g k r * g p s * traceTransform g (fun l m n => traceHessian x l m n k p) a b c := by
  simp only [traceHessian,trace_ordered_span,traceTransform,mul_add,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [mul_comm (g _ s) (g _ r)]

theorem trace_span_contract (x : Fin 50 → F) (g : M) (hg : g.det ≠ 0) (i j r s : N) :
    traceMatrix (pfaffianVectorTransform x g 1) (i,r) (s,j) =
      g.det * ∑ k, ∑ p, g k r * g p s * ∑ a, ∑ b, g⁻¹ i a * g⁻¹ j b * traceMatrix x (a,k) (p,b) := by
  change traceContract (fun a b c => traceHessian (pfaffianVectorTransform x g 1) a b c r s)
    (traceDelta i) (traceDelta j) = _
  simp_rw [trace_hessian_span]
  rw [trace_contract_linear]
  simp_rw [trace_contract_change g hg]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro p _
  rw [trace_contract_pair]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  unfold traceMatrix
  simp only [of_apply]
  ring


open scoped Kronecker

theorem trace_span_matrix (x : Fin 50 → F) (g : M) (hg : g.det ≠ 0) :
    traceMatrix (pfaffianVectorTransform x g 1) =
      g.det • (g⁻¹ ⊗ₖ g.transpose * traceMatrix x * (g ⊗ₖ (g⁻¹).transpose)) := by
  ext ⟨i,r⟩ ⟨s,j⟩
  rw [trace_span_contract x g hg]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fintype.sum_prod_type,
    kronecker_apply,transpose_apply,Finset.sum_mul,Finset.mul_sum]
  conv_rhs =>
    arg 2; ext p; arg 2; ext b
    rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext p
    rw [Finset.sum_comm]
    arg 2; ext k
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem trace_right_matrix (x : Fin 50 → F) (h : M) (hh : h.det ≠ 0) :
    traceMatrix (pfaffianVectorTransform x 1 h) = h.det^2 • traceMatrix x := by
  ext ⟨i,r⟩ ⟨s,j⟩
  simp only [traceMatrix,of_apply,traceContract,trace_hessian_right x h hh,Matrix.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  ring


omit [CharZero F] in
theorem trace_kronecker_inverse (g : M) (hg : g.det ≠ 0) :
    (g ⊗ₖ (g⁻¹).transpose) * (g⁻¹ ⊗ₖ g.transpose) = 1 := by
  rw [←mul_kronecker_mul,←transpose_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),
    transpose_one,one_kronecker_one]

omit [CharZero F] in
theorem trace_conjugate {ι : Type} [Fintype ι] [DecidableEq ι]
    (L R T : Matrix ι ι F) (h : R * L = 1) (d : ℕ) (hd : 0 < d) :
    Matrix.trace ((L * T * R)^d) = Matrix.trace (T^d) := by
  have he : (L * T * R)^d = L * T^d * R := by
    induction d,hd using Nat.le_induction with
    | base => simp
    | succ d _ ih =>
      rw [pow_succ,pow_succ,ih,mul_assoc (L * T^d) R,←mul_assoc R (L*T),←mul_assoc R L,h,one_mul]
      simp only [mul_assoc]
  rw [he,trace_mul_comm,←mul_assoc R L,h,one_mul]

theorem trace_power_relative (x : Fin 50 → F) (g h : M) (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (d : ℕ) (hd : 0 < d) :
    Matrix.trace (traceMatrix (pfaffianVectorTransform x g h)^d) =
      (g.det * h.det^2)^d * Matrix.trace (traceMatrix x ^ d) := by
  rw [show pfaffianVectorTransform x g h =
      pfaffianVectorTransform (pfaffianVectorTransform x g 1) 1 h by
        rw [pfaffianVectorTransform_mul,mul_one,one_mul],
    trace_right_matrix _ h hh,trace_span_matrix x g hg,smul_smul,mul_comm (h.det^2),
    smul_pow,trace_smul,smul_eq_mul,trace_conjugate _ _ _ (trace_kronecker_inverse g hg) d hd]

end SelmerRank.HigherRecord
