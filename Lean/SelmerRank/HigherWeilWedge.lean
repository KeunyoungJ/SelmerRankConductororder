import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-! Lift proportional determinant polynomials from large residue fields
using a single integral base point. Extend the resulting identities
from pairs of coordinate columns to arbitrary columns. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank.HigherWeilWedge

theorem int_zero {a : ℤ} (N : ℕ) (h : ∀ p : ℕ, p.Prime → N < p → (a : ZMod p) = 0) : a = 0 := by
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (max N a.natAbs + 1)
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp (h p pr (by omega))
  by_contra hn
  have he : p ∣ a.natAbs := by
    obtain ⟨t,ht⟩ := hd
    rw [ht,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_right _ _
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) he
  omega

theorem poly_zero {σ : Type} (P : MvPolynomial σ ℤ) (N : ℕ)
    (h : ∀ p : ℕ, p.Prime → N < p → MvPolynomial.map (Int.castRingHom (ZMod p)) P = 0) :
    P = 0 := by
  ext d
  change P.coeff d = 0
  apply int_zero N
  intro p hp hN
  have he := congrArg (fun A : MvPolynomial σ (ZMod p) => A.coeff d) (h p hp hN)
  rw [coeff_map] at he
  exact he

theorem lift {σ ι : Type} (P Q : ι → MvPolynomial σ ℤ) (j : ι) (x : σ → ℤ) (N : ℕ)
    (h : ∀ p : ℕ, p.Prime → N < p → ∃ c : ZMod p, ∀ i,
      MvPolynomial.map (Int.castRingHom (ZMod p)) (P i) =
        C c * MvPolynomial.map (Int.castRingHom (ZMod p)) (Q i)) (i : ι) :
    C (eval x (Q j)) * P i = C (eval x (P j)) * Q i := by
  apply sub_eq_zero.mp
  apply poly_zero _ N
  intro p hp hN
  obtain ⟨c,hc⟩ := h p hp hN
  let f := Int.castRingHom (ZMod p)
  have he : f (eval x (P j)) = c * f (eval x (Q j)) := by
    rw [eval₂_comp,eval₂_comp,← eval_map,← eval_map]
    rw [show MvPolynomial.map f (P j) = _ from hc j,map_mul,eval_C]
  rw [map_sub,map_mul,map_mul,map_C,map_C,hc i,he,map_mul]
  ring

theorem zmod_ne {p a : ℕ} (ha : 0 < a) (hp : a < p) : (a : ZMod p) ≠ 0 :=
  fun h => hp.not_ge (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a p).mp h))

section Columns

variable {R : Type} [CommRing R] {n m : ℕ}

def augment (e : Fin m ⊕ Fin 2 ≃ Fin n) (T : Matrix (Fin n) (Fin m) R)
    (U : Matrix (Fin n) (Fin 2) R) : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) R :=
  fromCols (T.submatrix e id) (U.submatrix e id)

omit [CommRing R] in
theorem augment_update (e : Fin m ⊕ Fin 2 ≃ Fin n) (T : Matrix (Fin n) (Fin m) R)
    (U : Matrix (Fin n) (Fin 2) R) (j : Fin 2) (x : Fin n → R) :
    augment e T (U.updateCol j x) =
      (augment e T U).updateCol (Sum.inr j) (x ∘ e) := by
  apply Matrix.ext
  intro i l
  cases l <;> simp [augment,updateCol_apply]

def columnMap (e : Fin m ⊕ Fin 2 ≃ Fin n) (T : Matrix (Fin n) (Fin m) R)
    (U : Matrix (Fin n) (Fin 2) R) (j : Fin 2) : (Fin n → R) →ₗ[R] R where
  toFun x := (augment e T (U.updateCol j x)).det
  map_add' x y := by
    simp only [augment_update,show (x+y) ∘ e = x ∘ e + y ∘ e from rfl,det_updateCol_add]
  map_smul' t x := by
    simp only [augment_update,show (t • x) ∘ e = t • (x ∘ e) from rfl,det_updateCol_smul]
    rfl

def jacMap (D : Matrix (Fin 2) (Fin n) R) (U : Matrix (Fin n) (Fin 2) R)
    (j : Fin 2) : (Fin n → R) →ₗ[R] R where
  toFun x := (D * U.updateCol j x).det
  map_add' x y := by
    rw [mul_updateCol,mul_updateCol,mul_updateCol,mulVec_add,det_updateCol_add]
  map_smul' t x := by
    rw [mul_updateCol,mul_updateCol,mulVec_smul,det_updateCol_smul]
    rfl

def standard (i l : Fin n) : R := if i = l then 1 else 0

theorem one_column (e : Fin m ⊕ Fin 2 ≃ Fin n) (T : Matrix (Fin n) (Fin m) R)
    (D : Matrix (Fin 2) (Fin n) R) (U : Matrix (Fin n) (Fin 2) R)
    (a b : R) (j : Fin 2)
    (h : ∀ i, a * (augment e T (U.updateCol j (standard i))).det =
      b * (D * U.updateCol j (standard i)).det) :
    a * (augment e T U).det = b * (D*U).det := by
  have hh (x : Fin n → R) : a * columnMap e T U j x = b * jacMap D U j x := by
    rw [LinearMap.pi_apply_eq_sum_univ,LinearMap.pi_apply_eq_sum_univ (jacMap D U j),
      Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change a * (x i * (augment e T (U.updateCol j (standard i))).det) =
      b * (x i * (D * U.updateCol j (standard i)).det)
    rw [mul_left_comm a,h i,mul_left_comm]
  have h' := hh (fun i => U i j)
  change a * (augment e T (U.updateCol j (fun i => U i j))).det =
    b * (D * U.updateCol j (fun i => U i j)).det at h'
  rwa [updateCol_eq_self] at h'

def basisColumns (i j : Fin n) : Matrix (Fin n) (Fin 2) R :=
  fun l r => if r = 0 then if l = i then 1 else 0 else if l = j then 1 else 0

theorem columns (e : Fin m ⊕ Fin 2 ≃ Fin n) (T : Matrix (Fin n) (Fin m) R)
    (D : Matrix (Fin 2) (Fin n) R) (U : Matrix (Fin n) (Fin 2) R)
    (a b : R)
    (h : ∀ i j, a * (augment e T (basisColumns i j)).det =
      b * (D * basisColumns i j).det) :
    a * (augment e T U).det = b * (D*U).det := by
  apply one_column e T D U a b 0
  intro i
  apply one_column e T D _ a b 1
  intro j
  have he : (U.updateCol 0 (standard i)).updateCol 1 (standard j) = basisColumns i j := by
    apply Matrix.ext
    intro l r
    fin_cases r <;> simp [standard,basisColumns,eq_comm]
  rw [he]
  exact h i j

end Columns

end SelmerRank.HigherWeilWedge
