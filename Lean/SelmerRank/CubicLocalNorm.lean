import SelmerRank.CubicTameNorm
import Mathlib.RingTheory.Discriminant
import Mathlib.FieldTheory.Galois.Infinite

/-! Descent of the three split coordinates of a cyclic cubic norm. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option Elab.async false
noncomputable section
open Matrix Module
open scoped Classical

namespace SelmerRank.CubicLocalNorm

variable {E L M : Type} [Field E] [Field L] [Field M] [Algebra E L] [Algebra E M]
  [IsGalois E L]

local notation "Λ" => AlgebraicClosure M


theorem order_three (σ : L ≃ₐ[E] L) (hσ : σ ≠ 1) (b : Basis (Fin 3) E L) :
    orderOf σ = 3 := by
  let : Module.Finite E L := Module.Finite.of_basis b
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 : σ ^ 3 = 1 := by
    rw [← show finrank E L = 3 by rw [finrank_eq_card_basis b,Fintype.card_fin],
      ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  exact orderOf_eq_prime h3 hσ

def embedding (σ : L ≃ₐ[E] L) (i : L →ₐ[E] Λ) (j : Fin 3) : L →ₐ[E] Λ :=
  i.comp (σ^j.val).toAlgHom

theorem embeddings_bijective (σ : L ≃ₐ[E] L) (hσ : σ ≠ 1) (b : Basis (Fin 3) E L)
    (i : L →ₐ[E] Λ) : Function.Bijective (embedding σ i) := by
  let : Module.Finite E L := Module.Finite.of_basis b
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro j k h
    have he : σ ^ j.val = σ ^ k.val :=
      AlgEquiv.ext fun y => i.injective (congrArg (fun e : L →ₐ[E] Λ => e y) h)
    have ho := order_three σ hσ b
    exact Fin.ext (pow_injOn_Iio_orderOf (x:=σ)
      (by rw [ho]; exact j.isLt) (by rw [ho]; exact k.isLt) he)
  · rw [AlgHom.card,finrank_eq_card_basis b]

def W (σ : L ≃ₐ[E] L) (b : Basis (Fin 3) E L) (i : L →ₐ[E] Λ) :
    Matrix (Fin 3) (Fin 3) Λ :=
  Matrix.of fun j k => i ((σ^j.val) (b k))

theorem W_regular (σ : L ≃ₐ[E] L) (hσ : σ ≠ 1) (b : Basis (Fin 3) E L)
    (i : L →ₐ[E] Λ) : (W σ b i).det ≠ 0 := by
  let : Module.Finite E L := Module.Finite.of_basis b
  let e := Equiv.ofBijective _ (embeddings_bijective σ hσ b i)
  have he : W σ b i = (Algebra.embeddingsMatrixReindex E Λ b e)ᵀ := rfl
  rw [he,Matrix.det_transpose,← pow_ne_zero_iff two_ne_zero,
    ← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two]
  exact (map_ne_zero_iff _ (algebraMap E Λ).injective).mpr (Algebra.discr_not_zero_of_basis _ _)

theorem exists_shift (σ : L ≃ₐ[E] L) (hσ : σ ≠ 1) (b : Basis (Fin 3) E L)
    (i : L →ₐ[E] Λ) (τ : Λ ≃ₐ[M] Λ) :
    ∃! r : Fin 3, ∀ y, τ (i y) = i ((σ^r.val) y) := by
  let f : L →ₐ[E] Λ := (τ.restrictScalars E).toAlgHom.comp i
  obtain ⟨r,hr⟩ := (embeddings_bijective σ hσ b i).2 f
  refine ⟨r,fun y => congrArg (fun e : L →ₐ[E] Λ => e y) hr.symm,?_⟩
  intro r' hr'
  exact (embeddings_bijective σ hσ b i).1 ((AlgHom.ext fun y => (hr' y).symm).trans hr.symm)

theorem W_shift (σ : L ≃ₐ[E] L) (hσ : σ ≠ 1) (b : Basis (Fin 3) E L) (i : L →ₐ[E] Λ)
    (τ : Λ ≃ₐ[M] Λ) (r : Fin 3) (hr : ∀ y, τ (i y) = i ((σ^r.val) y)) (j k : Fin 3) :
    τ (W σ b i j k) = W σ b i (j+r) k := by
  change τ (i ((σ^j.val) (b k))) = i ((σ^(j+r).val) (b k))
  have hm := pow_mod_orderOf σ (j.val + r.val)
  rw [order_three σ hσ b] at hm
  rw [hr,← AlgEquiv.mul_apply,← pow_add,Fin.val_add,Nat.add_comm r.val,hm]


omit [IsGalois E L] in
theorem eigen_row (b : Basis (Fin 3) E L) (f : L →ₐ[E] Λ) (l k : Fin 3) :
    (∑ s, f (b s) * algebraMap E Λ (Algebra.leftMulMatrix b (b l) s k)) =
    f (b l) * f (b k) := by
  have h := congrArg f (b.sum_repr (b l * b k))
  rw [map_sum, map_mul f] at h
  simp_rw [Algebra.leftMulMatrix_eq_repr_mul]
  simpa only [Algebra.smul_def,map_mul,AlgHom.commutes,mul_comm] using h

omit [IsGalois E L] in
theorem normAt_map (b : Basis (Fin 3) E L) (x : Fin 3 → M) :
    algebraMap M Λ (CubicTameNorm.normAt b (algebraMap E M) x) =
    CubicTameNorm.normAt b (algebraMap E Λ) (fun j => algebraMap M Λ (x j)) := by
  rw [CubicTameNorm.normAt,CubicTameNorm.normAt,RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,map_sum,map_mul,
    IsScalarTower.algebraMap_apply E M Λ]


omit [IsGalois E L] in
theorem diagonalization (σ : L ≃ₐ[E] L) (b : Basis (Fin 3) E L)
    (i : L →ₐ[E] Λ) (x : Fin 3 → Λ) :
    W σ b i * Matrix.of (fun p q : Fin 3 =>
      ∑ l, x l * algebraMap E Λ (Algebra.leftMulMatrix b (b l) p q)) =
    Matrix.diagonal (W σ b i *ᵥ x) * W σ b i := by
  ext j k
  rw [Matrix.mul_apply,Matrix.diagonal_mul]
  simp only [Matrix.of_apply,Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have he : (∑ s, W σ b i j s * algebraMap E Λ (Algebra.leftMulMatrix b (b l) s k)) =
      W σ b i j l * W σ b i j k := eigen_row b (embedding σ i j) l k
  rw [mul_comm (W σ b i j l),mul_assoc,← he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _

theorem normAt_split (σ : L ≃ₐ[E] L) (hσ : σ ≠ 1) (b : Basis (Fin 3) E L)
    (i : L →ₐ[E] Λ) (x : Fin 3 → Λ) :
    CubicTameNorm.normAt b (algebraMap E Λ) x = ∏ j, (W σ b i *ᵥ x) j := by
  have h := congrArg Matrix.det (diagonalization σ b i x)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm _ (W σ b i).det] at h
  exact mul_left_cancel₀ (W_regular σ hσ b i) h


variable [CharZero M]

theorem exists_coordinates (σ : L ≃ₐ[E] L) (hσ : σ ≠ 1) (b : Basis (Fin 3) E L)
    (i : L →ₐ[E] Λ) (u : Fin 3 → Λ)
    (he : ∀ τ : Λ ≃ₐ[M] Λ, ∃ r : Fin 3,
      (∀ y, τ (i y) = i ((σ^r.val) y)) ∧ ∀ j, τ (u j) = u (j+r)) :
    ∃ x : Fin 3 → M, W σ b i *ᵥ (fun k => algebraMap M Λ (x k)) = u := by
  let X := (W σ b i)⁻¹ *ᵥ u
  have hx : W σ b i *ᵥ X = u := by
    unfold X
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (W_regular σ hσ b i)),Matrix.one_mulVec]
  have hfix (τ : Λ ≃ₐ[M] Λ) : (fun k => τ (X k)) = X := by
    apply Matrix.mulVec_injective_of_det_ne_zero (W_regular σ hσ b i)
    obtain ⟨r,hr,hτ⟩ := he τ
    rw [hx]
    funext j
    have hh := congrArg τ (congrFun hx (j-r))
    change τ (∑ k, W σ b i (j-r) k * X k) = τ (u (j-r)) at hh
    simp only [map_sum,map_mul,W_shift σ hσ b i τ r hr,hτ,sub_add_cancel] at hh
    exact hh
  have hdesc (k : Fin 3) : ∃ a : M, algebraMap M Λ a = X k :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=M) (X k)).mpr
      (fun τ => congrFun (hfix τ) k)
  choose x hx' using hdesc
  refine ⟨x,?_⟩
  rw [show (fun k => algebraMap M Λ (x k)) = X from funext hx',hx]

theorem descent (σ : L ≃ₐ[E] L) (hσ : σ ≠ 1) (b : Basis (Fin 3) E L)
    (i : L →ₐ[E] Λ) (u : Fin 3 → Λ) (t : E)
    (hu : ∏ j, u j = algebraMap E Λ t)
    (he : ∀ τ : Λ ≃ₐ[M] Λ, ∃ r : Fin 3,
      (∀ y, τ (i y) = i ((σ^r.val) y)) ∧ ∀ j, τ (u j) = u (j+r)) :
    ∃ x : Fin 3 → M, CubicTameNorm.normAt b (algebraMap E M) x = algebraMap E M t := by
  obtain ⟨x,hx⟩ := exists_coordinates σ hσ b i u he
  refine ⟨x,(algebraMap M Λ).injective ?_⟩
  rw [normAt_map,normAt_split σ hσ b i,hx,hu,IsScalarTower.algebraMap_apply E M Λ]

end SelmerRank.CubicLocalNorm
