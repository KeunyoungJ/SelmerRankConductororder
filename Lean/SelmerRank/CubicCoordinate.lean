import SelmerRank.CubicShift

/-! A cyclic monomial matrix and the coordinates obtained by comparing
the shifted projections of a vector defined over the local base field. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open Matrix
open scoped Classical MatrixGroups
namespace SelmerRank.CubicCoordinate
open CubicAdjointDescent

variable {M F : Type} [Field M] [Field F]
local notation "V" => Fin 3 → F
local notation "D" => GL (Fin 3) F

open CubicShift

theorem shift_mulVec (w x : V) (i : Fin 3) :
    (weightedShift w *ᵥ x) (i+1) = w i * x i := by
  rw [weightedShift, Matrix.sum_mulVec,Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp [mulVec,dotProduct,Matrix.single_apply]
  · intro j _ hj
    simp [mulVec,dotProduct,hj]
  · simp

theorem projection (i : Fin 3) (x : V) :
    Matrix.single i i (1:F) *ᵥ x = x i • Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst j
    simp [mulVec,dotProduct,Matrix.single_apply]
  · simp [mulVec,dotProduct,h,Ne.symm h]

theorem nonzero_coordinates [Infinite M] (φ : M →+* F) (A : D) :
    ∃ z : Fin 3 → M, ∀ i, (A.val *ᵥ (fun j => φ (z j))) i ≠ 0 := by
  let L (i : Fin 3) (z : Fin 3 → M) := (A.val *ᵥ (fun j => φ (z j))) i
  have hd (i : Fin 3) : ∃ z, L i z ≠ 0 := by
    by_contra! h
    have hrow (j : Fin 3) : A.val i j = 0 := by
      have he := h (Pi.single j 1)
      simpa [L,mulVec,dotProduct,Pi.single_apply,apply_ite φ] using he
    have he := congrArg (fun X : Mat F => X i i) A.mul_inv
    simp [Matrix.mul_apply,hrow] at he
  have hall (s : Finset (Fin 3)) : ∃ z, ∀ i ∈ s, L i z ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨y,hy⟩ := hd i
      let bad (k : Fin 3) := Function.invFun φ (L k x / (-L k y))
      obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset ((insert i s).image (fun k => bad k))
      refine ⟨x + r • y,?_⟩
      intro k hk he
      have eqn : L k x + φ r * L k y = 0 := by
        have hv : (fun j => φ ((x + r • y) j)) =
            (fun j => φ (x j)) + φ r • (fun j => φ (y j)) := by
          ext j
          simp
        unfold L at he
        rw [hv,mulVec_add,mulVec_smul] at he
        exact he
      have hn : L k y ≠ 0 := by
        intro hz
        rcases Finset.mem_insert.mp hk with rfl|hm
        · exact hy hz
        · exact hx k hm (by simpa [hz] using eqn)
      apply hr
      exact Finset.mem_image.mpr ⟨k,hk,by
        have hr : φ r = L k x / (-L k y) := (eq_div_iff (neg_ne_zero.mpr hn)).mpr (by
          rw [mul_neg]; exact (eq_neg_of_add_eq_zero_left eqn).symm)
        exact (congrArg (Function.invFun φ) hr.symm).trans (Function.leftInverse_invFun φ.injective r)⟩
  obtain ⟨z,hz⟩ := hall Finset.univ
  exact ⟨z,fun i => hz i (Finset.mem_univ _)⟩

theorem ratio (A : D) (w z : V) (hx : ∀ i, ((A⁻¹).val *ᵥ z) i ≠ 0) :
    ∃ u : V, ∏ j, u j = ∏ j, w j ∧
      ∀ j, conjMat A (Matrix.single j j 1) *ᵥ z ≠ 0 ∧
        conjMat A (Matrix.single (j+1) (j+1) 1) *ᵥ (conjMat A (weightedShift w) *ᵥ z) =
          u j • (conjMat A (Matrix.single (j+1) (j+1) 1) *ᵥ z) := by
  let x := (A⁻¹).val *ᵥ z
  refine ⟨fun j => w j * x j / x (j+1),?_,?_⟩
  · rw [Finset.prod_div_distrib, Finset.prod_mul_distrib,
      show ∏ j, x (j+1) = ∏ j, x j from Equiv.prod_comp (Equiv.addRight (1:Fin 3)) x,
      mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.mpr (fun j _ => hx j))]
  intro j
  simp only [conjMat,←mulVec_mulVec,projection,mulVec_smul]
  constructor
  · apply smul_ne_zero (hx j)
    intro h
    have he := congrArg ((A⁻¹).val *ᵥ ·) h
    rw [mulVec_zero,mulVec_mulVec,A.inv_mul,one_mulVec] at he
    exact (one_ne_zero (α:=F)) (by simpa using congrFun he j)
  · rw [mulVec_mulVec _ (A⁻¹).val A.val,A.inv_mul,one_mulVec,shift_mulVec,smul_smul,
      div_mul_cancel₀ _ (hx (j+1))]

theorem equivariance (τ : F →+* F) (r : Fin 3) (P : Fin 3 → Mat F) (Z : Mat F) (z u : V)
    (hz : ∀ i, τ (z i) = z i) (hZ : Z.map τ = Z)
    (hp : ∀ i, (P i).map τ = P (i+r))
    (hu : ∀ j, P j *ᵥ z ≠ 0 ∧ P (j+1) *ᵥ (Z *ᵥ z) = u j • (P (j+1) *ᵥ z)) :
    ∀ j, τ (u j) = u (j+r) := by
  intro j
  have hm (B : Mat F) (v : V) : (fun i => τ ((B *ᵥ v) i)) =
      B.map τ *ᵥ (fun i => τ (v i)) := funext (τ.map_mulVec B v)
  have he := congrArg (fun x : V => fun i => τ (x i)) (hu j).2
  rw [hm,hm,hp,hZ,funext hz,add_right_comm, (hu (j+r)).2] at he
  have hs : (fun i => τ ((u j • (P (j+1) *ᵥ z)) i)) =
      τ (u j) • (P (j+r+1) *ᵥ z) := by
    ext i
    rw [Pi.smul_apply,smul_eq_mul,map_mul,τ.map_mulVec,hp,show τ ∘ z = z from funext hz,add_right_comm]
    rfl
  rw [hs] at he
  exact (smul_left_injective F (hu (j+r+1)).1) he.symm

theorem fixed_vector (w : V) (hw : ∏ i, w i = 1) :
    ∃ x : V, x ≠ 0 ∧ weightedShift w *ᵥ x = x := by
  refine ⟨![1,w 0,w 1 * w 0],fun h => one_ne_zero (congrFun h 0 : (1:F) = 0),?_⟩
  ext i
  have he := shift_mulVec w ![1,w 0,w 1 * w 0] (i-1)
  rw [sub_add_cancel] at he
  rw [he]
  fin_cases i
  · change w 2 * (w 1 * w 0) = 1
    rw [Fin.prod_univ_three] at hw
    exact (by ac_rfl : w 2 * (w 1 * w 0) = w 0 * w 1 * w 2).trans hw
  · exact mul_one _
  · rfl

theorem proportional (w x y : V) (hx : weightedShift w *ᵥ x = x) (hy : weightedShift w *ᵥ y = y)
    (hn : x ≠ 0) : ∃ c : F, y = c • x := by
  have h1 (v : V) (hv : weightedShift w *ᵥ v = v) : v 1 = w 0 * v 0 :=
    by
      have he := shift_mulVec w v 0
      rw [hv] at he
      exact he
  have h2 (v : V) (hv : weightedShift w *ᵥ v = v) : v 2 = w 1 * v 1 :=
    by
      have he := shift_mulVec w v 1
      rw [hv] at he
      exact he
  have h0 : x 0 ≠ 0 := by
    intro h
    apply hn
    ext i
    fin_cases i
    · exact h
    · exact (h1 x hx).trans (by rw [h,mul_zero]; rfl)
    · exact (h2 x hx).trans (by rw [h1 x hx,h,mul_zero,mul_zero]; rfl)
  refine ⟨y 0 / x 0,?_⟩
  ext i
  rw [Pi.smul_apply,smul_eq_mul]
  fin_cases i
  · exact (div_mul_cancel₀ _ h0).symm
  · change y 1 = _ * x 1
    rw [h1 y hy,h1 x hx,mul_left_comm,div_mul_cancel₀ _ h0]
  · change y 2 = _ * x 2
    rw [h2 y hy,h2 x hx,h1 y hy,h1 x hx,mul_left_comm (y 0 / x 0),
      mul_left_comm (y 0 / x 0),div_mul_cancel₀ _ h0]

end SelmerRank.CubicCoordinate
