import SelmerRank.HigherQuadraticLift
import SelmerRank.HigherMinorOrders
import SelmerRank.RepresentationSpanCongruence

/-! The two-coordinate Hensel step at the first vector, with a
Jacobian minor that is stable under perturbing the pencil. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
variable {R : Type} [CommRing R]

def firstJacobian (Q : Fin 2 → Matrix (Fin 4) (Fin 4) R) (s : Fin 2 → Fin 4) :
    Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j => Q i (s j) 0 + Q i 0 (s j)

theorem first_expand (Q : Matrix (Fin 4) (Fin 4) R) (s : Fin 2 → Fin 4)
    (w : Fin 2 → R) :
    let E := Matrix.of (fun i j => if i = s j then (1:R) else 0)
    let t := Pi.single (0:Fin 4) 1 + E *ᵥ w
    t ⬝ᵥ (Q *ᵥ t) =
      Q 0 0 + (∑ j, (Q (s j) 0 + Q 0 (s j))*w j) +
        w ⬝ᵥ ((Q.submatrix s s) *ᵥ w) := by
  intro E t
  have he : E.transpose * Q * E = Q.submatrix s s := by
    ext i j
    simp [Matrix.mul_apply,E,Matrix.submatrix_apply]
  have hd : w ⬝ᵥ ((Q.submatrix s s) *ᵥ w) = (E *ᵥ w) ⬝ᵥ (Q *ᵥ (E *ᵥ w)) := by
    rw [←he,←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  have ha : (E *ᵥ w) ⬝ᵥ (Q *ᵥ Pi.single 0 1) = ∑ j, Q (s j) 0 * w j := by
    rw [dotProduct_comm,dotProduct_mulVec]
    simp [vecMul,dotProduct,E,mul_comm]
  have hb : (Pi.single (0:Fin 4) 1) ⬝ᵥ (Q *ᵥ (E *ᵥ w)) = ∑ j, Q 0 (s j) * w j := by
    rw [dotProduct_mulVec]
    rw [dotProduct_mulVec,←transpose_transpose Q,vecMul_transpose,transpose_transpose]
    simp [vecMul,dotProduct,E,mul_comm]
  dsimp only [t]
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,ha,hb,hd]
  simp [add_mul,Finset.sum_add_distrib]
  abel

theorem first_jacobian_order (Q P : Fin 2 → Matrix (Fin 4) (Fin 4) (LocalIntegers v))
    (j : ℕ) (h : ∀ i r k, Q i r k - P i r k ∈ localResidueIdeal v j)
    (s : Fin 2 → Fin 4) (hd : (firstJacobian Q s).det ≠ 0)
    (hj : localNatOrder v (firstJacobian Q s).det < j) :
    (firstJacobian P s).det ≠ 0 ∧
      localNatOrder v (firstJacobian P s).det = localNatOrder v (firstJacobian Q s).det := by
  apply localNatOrder_eq_of_congruent v hd j hj
  rw [←Ideal.Quotient.eq]
  let φ := Ideal.Quotient.mk (localResidueIdeal v j)
  have e : (firstJacobian Q s).map φ = (firstJacobian P s).map φ := by
    ext i k
    simp only [Matrix.map_apply,firstJacobian,of_apply,map_add]
    exact congrArg₂ (·+·) (Ideal.Quotient.eq.mpr (h _ _ _)) (Ideal.Quotient.eq.mpr (h _ _ _))
  change φ _ = φ _
  rw [RingHom.map_det,RingHom.map_det]
  exact congrArg Matrix.det e


theorem first_lift (P : Fin 2 → Matrix (Fin 4) (Fin 4) (LocalIntegers v))
    (s : Fin 2 → Fin 4) (hd : (firstJacobian P s).det ≠ 0)
    (hb : ∀ i, P i 0 0 ∈ localResidueIdeal v (2*localNatOrder v (firstJacobian P s).det+1)) :
    ∃ t : Fin 4 → LocalIntegers v, t ≠ 0 ∧ ∀ i, t ⬝ᵥ (P i *ᵥ t) = 0 := by
  obtain ⟨w,hw,h⟩ := quadratic_lift v (fun i => P i 0 0) (firstJacobian P s)
    (fun i => (P i).submatrix s s) hd hb
  let E := Matrix.of (fun i j => if i = s j then (1:LocalIntegers v) else 0)
  refine ⟨Pi.single 0 1 + E *ᵥ w,?_,fun i => ?_⟩
  · intro he
    have hs : (E *ᵥ w) 0 ∈ localResidueIdeal v (localNatOrder v (firstJacobian P s).det+1) :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hw j)
    have h0 := congrFun he 0
    simp only [Pi.add_apply,Pi.single_eq_same,Pi.zero_apply] at h0
    rw [eq_neg_of_add_eq_zero_right h0] at hs
    have hu := (order_iff v _ (one_ne_zero : (1:LocalIntegers v) ≠ 0) _).mp
      (by simpa using neg_mem hs)
    have h₁ : localNatOrder v 1 = 0 := by
      apply residueThreshold_injective
      rw [←localNatOrder_val v _ one_ne_zero,OneMemClass.coe_one,map_one]
      simp [residueThreshold]
    omega
  · rw [first_expand]
    exact h i

theorem first_det (Q : Fin 2 → Matrix (Fin 4) (Fin 4) R)
    (hs : ∀ i, (Q i).transpose = Q i) (r k : Fin 4) :
    (firstJacobian Q ![r,k]).det = 4*(Q 0 r 0*Q 1 k 0 - Q 0 k 0*Q 1 r 0) := by
  have he (i : Fin 2) (j : Fin 4) : Q i 0 j = Q i j 0 := congrArg (fun A => A j 0) (hs i)
  simp [firstJacobian,det_fin_two,he]
  ring

end SelmerRank.HigherRecord
