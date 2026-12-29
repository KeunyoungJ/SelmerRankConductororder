import SelmerRank.HigherQuadricMarked

/-! The marked coordinates associated to a quadruple. The two
relations have the same determinant as the point-coordinate change. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Matrix
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F]

def markedChange (q m k e n v : F) : Matrix (Fin 4) (Fin 4) F :=
  !![2*q,2*m,1,-n;2*q*k,-2*q,k,0;-2*q*e,k^2,0,0;
     2*q*(v-2*m),2*m*(v-2*m),v-2*m,-v*n-1]

def markedRelation (k e : F) : Matrix (Fin 2) (Fin 2) F :=
  !![-k*e,-e;e^2-k^3,-k^2]

theorem marked_change_det (q m k e n v : F) (he : e=2*q+2*m*k) (hn : 2*q*n=k) :
    (markedChange q m k e n v).det = e^3 ∧ (markedRelation k e).det = e^3 := by
  constructor
  · rw [det_succ_row _ (2:Fin 4),Fin.sum_univ_four]
    simp [markedChange,det_fin_three,submatrix_apply,Fin.succAbove,he]
    linear_combination (2*m*(2*q+2*m*k)^2)*hn
  · simp [markedRelation,det_fin_two]
    ring

theorem marked_change_auxiliary [CharZero F] (q m k e n v z : F) (hq : q ≠ 0)
    (he : e=2*q+2*m*k) (hn : 2*q*n=k) (hv : e*v=-(k^2)) (hz : z=v^2-2*m*v-k) :
    (k*v+2*q)*n + z*(1+2*m*n)=0 ∧ k*n + v*(1+2*m*n)=0 := by
  rw [he] at hv
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:F) ≠ 0) hq)
    linear_combination (k*v+2*q+2*m*z)*hn + (2*q+2*m*k)*hz + (v-2*m)*hv
  · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:F) ≠ 0) hq)
    linear_combination (k+2*m*v)*hn + hv

theorem marked_change_apply (q m k e n v : F) (u : Fin 4 → F) (he : e=2*q+2*m*k) :
    let Z := u 2+2*m*u 1+2*q*u 0
    let a := Z-n*u 3
    markedChange q m k e n v *ᵥ u =
      ![a,k*Z-e*u 1,k^2*u 1-2*q*e*u 0,v*a-2*m*Z-u 3] := by
  dsimp only
  funext i
  fin_cases i <;> simp [markedChange,Matrix.mulVec,dotProduct,Fin.sum_univ_four,he] <;> ring

theorem marked_change_formula [CharZero F] (q m k e n v z : F) (hq : q ≠ 0)
    (he : e=2*q+2*m*k) (hn : 2*q*n=k) (hv : e*v=-(k^2)) (hz : z=v^2-2*m*v-k)
    (u : Fin 4 → F) :
    let w := v*(k-z)
    let H := markedChange q m k e n v *ᵥ u
    ![markedF' z (w+2*m*z+2*q) H,markedG' m k z w H] =
      markedRelation k e *ᵥ ![markedF u,markedG q m k u] := by
  obtain ⟨h₃,h₄⟩ := marked_change_auxiliary q m k e n v z hq he hn hv hz
  let Z := u 2+2*m*u 1+2*q*u 0
  let a := Z-n*u 3
  dsimp only
  rw [marked_change_apply q m k e n v u he]
  have h₀ := sub_eq_zero.mpr hn
  have h₁ : e*v+k^2=0 := by rw [hv,neg_add_cancel]
  have h₂ : z-v^2+2*m*v+k=0 := by linear_combination hz
  rw [he] at h₁
  funext i
  fin_cases i <;> simp [markedF,markedG,markedF',markedG',markedRelation,Matrix.mulVec,
    dotProduct,Fin.sum_univ_two,he]
  · linear_combination (Z-n*u 3)*u 3*h₃-(Z-n*u 3)*u 1*h₁-u 3*((2*q+2*m*k)*u 0-Z)*h₀
  · linear_combination ((k-z)*a*a+a*u 1*(2*q+2*m*k))*h₂+(k-z)*a*u 3*h₄+
      a*(-2*q*u 0+u 1*(v-2*m))*h₁+u 3*(2*m*(2*q+2*m*k)*u 0+2*k*u 1-k^2*u 0)*h₀

theorem marked_change_point (q m k e n v : F) (he : e=2*q+2*m*k) :
    markedChange q m k e n v *ᵥ ![1,0,-2*q,0] = (-2*q*e) • ![0,0,1,0] := by
  rw [marked_change_apply q m k e n v _ he]
  funext i
  fin_cases i <;> simp

end SelmerRank.HigherSiegel
