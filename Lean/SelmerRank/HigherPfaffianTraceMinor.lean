import SelmerRank.HigherPfaffianRelative

/-! The alternating contraction on five indices transforms by the determinant and two inverse rows. The complementary three indices are kept in order. -/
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

def traceDelta {R : Type} [CommRing R] (i j : N) : R := if i = j then 1 else 0

def traceSign {R : Type} [CommRing R] (σ : S) : R := (σ.sign.val : R)

def traceMinor (u v a b c : N → F) :=
  ∑ σ : S, traceSign σ * (u (σ 0) * v (σ 1) * a (σ 2) * b (σ 3) * c (σ 4))

theorem trace_minor_det (u v a b c : N → F) :
    traceMinor u v a b c = (Matrix.of ![u,v,a,b,c]).det := by
  rw [←det_transpose,det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  simp only [transpose_apply,of_apply,Fin.prod_univ_succ,Fin.prod_univ_zero,traceSign]
  norm_num
  ring_nf
  simp

theorem trace_minor_change (g : M) (hg : g.det ≠ 0) (i j a b c : N) :
    traceMinor (traceDelta i) (traceDelta j) (g a) (g b) (g c) =
      g.det * traceMinor (g⁻¹ i) (g⁻¹ j) (traceDelta a) (traceDelta b) (traceDelta c) := by
  rw [trace_minor_det,trace_minor_det,mul_comm,←det_mul]
  congr 1
  apply Matrix.ext
  intro p q
  have h : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg)
  fin_cases p
  · exact (congrArg (fun m : M => m i q) h).symm.trans rfl
  · exact (congrArg (fun m : M => m j q) h).symm.trans rfl
  · simp [Matrix.mul_apply,traceDelta]
  · simp [Matrix.mul_apply,traceDelta]
  · simp [Matrix.mul_apply,traceDelta]


def traceContract {R : Type} [CommRing R] (D : N → N → N → R) (u v : N → R) :=
  ∑ σ : S, traceSign σ * (u (σ 0) * v (σ 1) * D (σ 2) (σ 3) (σ 4))

def traceTransform (g : M) (D : N → N → N → F) (a b c : N) :=
  ∑ l, ∑ m, ∑ n, g l a * g m b * g n c * D l m n

theorem trace_contract_sum (g : M) (D : N → N → N → F) (u v : N → F) :
    traceContract (traceTransform g D) u v =
      ∑ l, ∑ m, ∑ n, traceMinor u v (g l) (g m) (g n) * D l m n := by
  unfold traceContract traceTransform traceMinor
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro σ _
  ring

theorem trace_contract_delta (D : N → N → N → F) (u v : N → F) :
    traceContract D u v =
      ∑ l, ∑ m, ∑ n, traceMinor u v (traceDelta l) (traceDelta m) (traceDelta n) * D l m n := by
  have he : traceTransform 1 D = D := by
    funext a b c
    simp [traceTransform,Matrix.one_apply]
  rw [←he,trace_contract_sum,he]
  simp only [show ∀ i, (1 : M) i = traceDelta i by intro i; funext j; rw [Matrix.one_apply,traceDelta]]

theorem trace_contract_change (g : M) (hg : g.det ≠ 0) (D : N → N → N → F) (i j : N) :
    traceContract (traceTransform g D) (traceDelta i) (traceDelta j) =
      g.det * traceContract D (g⁻¹ i) (g⁻¹ j) := by
  rw [trace_contract_sum,trace_contract_delta]
  simp only [trace_minor_change g hg,Finset.mul_sum,mul_assoc]


theorem trace_contract_pair (D : N → N → N → F) (u v : N → F) :
    traceContract D u v = ∑ a, ∑ b, u a * v b * traceContract D (traceDelta a) (traceDelta b) := by
  unfold traceContract
  simp only [Finset.mul_sum]
  conv_rhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm]
  simp [traceDelta]
  ring

theorem trace_contract_linear (g : M) (D : N → N → N → N → N → F)
    (r s : N) (u v : N → F) :
    traceContract (fun a b c => ∑ k, ∑ p, g k r * g p s * D a b c k p) u v =
      ∑ k, ∑ p, g k r * g p s * traceContract (fun a b c => D a b c k p) u v := by
  unfold traceContract
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro σ _
  ring

end SelmerRank.HigherRecord
