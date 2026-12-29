import SelmerRank.QuarticRootNormalization
import SelmerRank.RepresentationArithmetic

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R]

def fourLinearQuartic (a b : Fin 4 → R) : BinaryQuartic R :=
  ⟨a 0*a 1*a 2*a 3,
   b 0*a 1*a 2*a 3+a 0*b 1*a 2*a 3+a 0*a 1*b 2*a 3+a 0*a 1*a 2*b 3,
   b 0*b 1*a 2*a 3+b 0*a 1*b 2*a 3+b 0*a 1*a 2*b 3+
     a 0*b 1*b 2*a 3+a 0*b 1*a 2*b 3+a 0*a 1*b 2*b 3,
   a 0*b 1*b 2*b 3+b 0*a 1*b 2*b 3+b 0*b 1*a 2*b 3+b 0*b 1*b 2*a 3,
   b 0*b 1*b 2*b 3⟩

theorem fourLinearQuartic_eval (a b : Fin 4 → R) (x y : R) :
    (fourLinearQuartic a b).eval x y = ∏ i : Fin 4, (a i*x+b i*y) := by
  unfold fourLinearQuartic BinaryQuartic.eval
  simp [Fin.prod_univ_succ]
  ring

def BinaryQuartic.sum {ι : Type} (S : Finset ι) (f : ι → BinaryQuartic R) : BinaryQuartic R :=
  ⟨∑ i ∈ S,(f i).a₀,∑ i ∈ S,(f i).a₁,∑ i ∈ S,(f i).a₂,∑ i ∈ S,(f i).a₃,∑ i ∈ S,(f i).a₄⟩

theorem BinaryQuartic.sum_eval {ι : Type} (S : Finset ι) (f : ι → BinaryQuartic R) (x y : R) :
    (BinaryQuartic.sum S f).eval x y = ∑ i ∈ S, (f i).eval x y := by
  unfold BinaryQuartic.sum BinaryQuartic.eval
  simp only [Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]

/-- The five coefficients of 16 det(xQ+yP), obtained by expanding the four linear factors
in every term of the Leibniz determinant. -/
def quadricResolventQuartic (Q P : Matrix (Fin 4) (Fin 4) R) : BinaryQuartic R :=
  (BinaryQuartic.sum Finset.univ (fun σ : Equiv.Perm (Fin 4) =>
    (fourLinearQuartic (fun i => Q (σ i) i) (fun i => P (σ i) i)).scaleCoeffs
      ((Equiv.Perm.sign σ : ℤ) : R))).scaleCoeffs 16

theorem quadricResolventQuartic_eval (Q P : Matrix (Fin 4) (Fin 4) R) (x y : R) :
    (quadricResolventQuartic Q P).eval x y = quadricResolvent Q P x y := by
  rw [quadricResolventQuartic,BinaryQuartic.scaleCoeffs_eval,BinaryQuartic.sum_eval,quadricResolvent,Matrix.det_apply']
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [BinaryQuartic.scaleCoeffs_eval,fourLinearQuartic_eval]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_comm x,mul_comm y]

theorem quadricResolvent_linearCombination (Q P : Matrix (Fin 4) (Fin 4) R)
    (g : Matrix (Fin 2) (Fin 2) R) (x y : R) :
    quadricResolvent (g 0 0 • Q+g 0 1 • P) (g 1 0 • Q+g 1 1 • P) x y =
      quadricResolvent Q P (g 0 0*x+g 1 0*y) (g 0 1*x+g 1 1*y) := by
  unfold quadricResolvent
  congr 2
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

variable {F : Type} [Field F] [CharZero F]

def quadricPairTransform (Q P : Matrix (Fin 4) (Fin 4) F)
    (g : Matrix (Fin 2) (Fin 2) F) (h : Matrix (Fin 4) (Fin 4) F) :
    Matrix (Fin 4) (Fin 4) F × Matrix (Fin 4) (Fin 4) F :=
  (h.transpose*(g 0 0 • Q+g 0 1 • P)*h,
   h.transpose*(g 1 0 • Q+g 1 1 • P)*h)

theorem quadricPairTransform_resolvent (Q P : Matrix (Fin 4) (Fin 4) F)
    (g : Matrix (Fin 2) (Fin 2) F) (h : Matrix (Fin 4) (Fin 4) F)
    (hg : g.det*h.det = 1) :
    quadricResolventQuartic (quadricPairTransform Q P g h).1 (quadricPairTransform Q P g h).2 =
      (quadricResolventQuartic Q P).transform g.transpose := by
  have hg' : g.det ≠ 0 := by intro hn; rw [hn,zero_mul] at hg; exact zero_ne_one hg
  have hdet : h.det = g.det⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hg').mpr (by rw [mul_comm]; exact hg)
  apply BinaryQuartic.eq_of_eval_eq
  intro x y
  rw [quadricResolventQuartic_eval,quadricPairTransform,quadricResolvent_congruence,
    quadricResolvent_linearCombination,BinaryQuartic.transform_eval,quadricResolventQuartic_eval,
    Matrix.det_transpose,hdet]
  rfl

theorem quadricPairTransform_invariants (Q P : Matrix (Fin 4) (Fin 4) F)
    (g : Matrix (Fin 2) (Fin 2) F) (h : Matrix (Fin 4) (Fin 4) F)
    (hg : g.det*h.det = 1) :
    let f := quadricResolventQuartic (quadricPairTransform Q P g h).1 (quadricPairTransform Q P g h).2
    f.I = (quadricResolventQuartic Q P).I ∧ f.J = (quadricResolventQuartic Q P).J := by
  dsimp only
  rw [quadricPairTransform_resolvent Q P g h hg]
  have hg' : g.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    intro hn
    rw [hn,zero_mul] at hg
    exact zero_ne_one hg
  exact ⟨BinaryQuartic.transform_I _ _ hg',BinaryQuartic.transform_J _ _ hg'⟩

end SelmerRank
