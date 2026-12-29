import SelmerRank.HigherLowLift
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

/-! Finite field character sums for a symmetric pencil in four variables. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k : Type} [Field k] [Fintype k]

open AddChar
local notation "χ" => (MulChar.ringHomComp (quadraticChar k) (Int.castRingHom ℂ))
local notation "q" => Fintype.card k

theorem quadric_gauss_char (h₂ : ringChar k ≠ 2) (ψ : AddChar k ℂ) (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ ^ 4 = (q:ℂ)^2 := by
  have hc : χ ≠ 1 := by
    obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one h₂
    intro he
    have hw := congrArg (fun f : MulChar k ℂ => f a) he
    change ((quadraticChar k a : ℤ) : ℂ) = (1 : MulChar k ℂ) a at hw
    rw [ha] at hw
    have hn : a ≠ 0 := fun hz => by rw [hz,quadraticChar_zero] at ha; norm_num at ha
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hn)] at hw
    norm_num at hw
  have hu : MulChar.IsQuadratic χ := by
    intro x
    rcases quadraticChar_isQuadratic k x with hx|hx|hx
    · exact Or.inl (by simp [MulChar.ringHomComp_apply,hx])
    · exact Or.inr (Or.inl (by simp [MulChar.ringHomComp_apply,hx]))
    · exact Or.inr (Or.inr (by simp [MulChar.ringHomComp_apply,hx]))
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,gaussSum_sq hc hu hψ,mul_pow]
  have h : χ (-1) ^ 2 = 1 := by
    rw [←map_pow,neg_sq,one_pow,map_one]
  rw [h,one_mul]

theorem quadric_gauss_square (h₂ : ringChar k ≠ 2) (ψ : AddChar k ℂ) (hψ : ψ.IsPrimitive)
    (a : k) (ha : a ≠ 0) :
    ∑ x : k, ψ (a * (x*x)) = χ a * gaussSum χ ψ := by
  have hs : ∑ x : k, ψ (a * (x*x)) = gaussSum χ (ψ.mulShift a) := by
    rw [←Finset.sum_fiberwise Finset.univ (fun x : k => x^2)]
    have he (y : k) : (∑ x : k with x^2 = y, ψ (a * (x*x))) =
        χ y * ψ (a*y) + ψ (a*y) := by
      rw [Finset.sum_congr (rfl : (Finset.univ.filter fun x : k => x^2=y) = _) (g:=fun _ => ψ (a*y))
        (fun x hx => by rw [←pow_two,(Finset.mem_filter.mp hx).2]),Finset.sum_const,nsmul_eq_mul]
      have h := quadraticChar_card_sqrts h₂ y
      rw [show {x : k | x^2=y}.toFinset = Finset.univ.filter (fun x : k => x^2=y) by ext x; simp] at h
      rw [←Int.cast_natCast,h,Int.cast_add,Int.cast_one,add_mul,one_mul]
      rfl
    simp_rw [he,Finset.sum_add_distrib]
    rw [show (∑ y : k, ψ (a*y)) = 0 from by
      simp_rw [mul_comm a]
      rw [sum_mulShift a hψ,ite_eq_right ha,Nat.cast_zero],add_zero]
    rfl
  rw [hs]
  have ht := gaussSum_mulShift χ ψ (Units.mk0 a ha)
  change χ a * gaussSum χ (ψ.mulShift a) = gaussSum χ ψ at ht
  rw [←ht,←mul_assoc,←pow_two,←map_pow]
  have hx : χ (a^2) = 1 := by simp [MulChar.ringHomComp_apply,quadraticChar_sq_one' ha]
  rw [hx,one_mul]


theorem quadric_diagonal (h₂ : 2 ≠ (0:k)) (M : Matrix (Fin 4) (Fin 4) k)
    (hM : M.transpose = M) :
    ∃ (w : Fin 4 → k) (e : (Fin 4 → k) ≃ₗ[k] (Fin 4 → k)),
      (∀ x, e x ⬝ᵥ (M *ᵥ e x) = ∑ i, w i * (x i*x i)) ∧
      (diagonal w).rank = M.rank ∧
      (quadraticChar k (diagonal w).det) = quadraticChar k M.det := by
  let : Invertible (2:k) := invertibleOfNonzero h₂
  have hw := M.toQuadraticForm'.equivalent_weightedSumSquares
  rw [Module.finrank_pi, Fintype.card_fin] at hw
  obtain ⟨w,⟨e⟩⟩ := hw
  let f := e.symm.toLinearEquiv
  have hf (x : Fin 4 → k) : f x ⬝ᵥ (M *ᵥ f x) = ∑ i, w i * (x i*x i) := by
    have hw := e.symm.map_app x
    unfold Matrix.toQuadraticForm' at hw
    rw [QuadraticMap.weightedSumSquares_apply, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply'] at hw
    exact hw
  let A := f.toLinearMap.toMatrix'
  have ha : A.det ≠ 0 := by
    apply isUnit_iff_ne_zero.mp
    rw [←Matrix.isUnit_iff_isUnit_det,LinearMap.isUnit_toMatrix'_iff]
    exact ⟨⟨f.toLinearMap,f.symm.toLinearMap,by ext; simp,by ext; simp⟩,rfl⟩
  have he : A.transpose * M * A = diagonal w := by
    have h₁ : (A.transpose * M * A).transpose = A.transpose * M * A := by
      rw [transpose_mul,transpose_mul,hM,transpose_transpose,mul_assoc]
    have h₂' : (diagonal w).transpose = diagonal w := diagonal_transpose _
    have h (x : Fin 4 → k) : x ⬝ᵥ ((A.transpose * M * A) *ᵥ x) = x ⬝ᵥ (diagonal w *ᵥ x) := by
      rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,
        show A *ᵥ x = f x from LinearMap.toMatrix'_mulVec _ _,hf]
      simp [mulVec,dotProduct,diagonal_apply,mul_comm,mul_left_comm]
    ext i j
    let x : Fin 4 → k := Pi.single i (1:k)
    let y : Fin 4 → k := Pi.single j (1:k)
    have hp := h (x+y)
    rw [mulVec_add,mulVec_add,add_dotProduct,add_dotProduct,dotProduct_add,
      dotProduct_add,dotProduct_add,dotProduct_add,h x,h y] at hp
    have hs {T : Matrix (Fin 4) (Fin 4) k} (hT : T.transpose = T) :
        x ⬝ᵥ (T *ᵥ y) = y ⬝ᵥ (T *ᵥ x) := by
      rw [dotProduct_mulVec,←transpose_transpose T,vecMul_transpose,transpose_transpose,hT,
        dotProduct_comm]
    rw [hs h₁,hs h₂'] at hp
    have hd : 2*(y ⬝ᵥ ((A.transpose * M * A) *ᵥ x)) = 2*(y ⬝ᵥ (diagonal w *ᵥ x)) := by
      linear_combination hp
    rw [←hs h₁,←hs h₂'] at hd
    simpa only [x,y,single_dotProduct,mulVec_single_one,one_mul,Matrix.col_apply] using mul_left_cancel₀ h₂ hd
  refine ⟨w,f,hf,?_,?_⟩
  · rw [←he,rank_mul_eq_left_of_det_ne_zero _ _ ha,rank_mul_eq_right_of_det_ne_zero _ _ (by rwa [det_transpose])]
  · rw [←he,det_mul,det_mul,det_transpose,mul_right_comm,←pow_two,map_mul,quadraticChar_sq_one' ha,one_mul]



theorem quadric_gauss_product (h₂ : ringChar k ≠ 2) (ψ : AddChar k ℂ) (hψ : ψ.IsPrimitive)
    (w : Fin 4 → k) (a : k) (ha : a ≠ 0) :
    (∑ x : Fin 4 → k, ψ (a * ∑ i, w i * (x i*x i))) =
      (q:ℂ) ^ (4 - (diagonal w).rank) *
        (χ a * gaussSum χ ψ) ^ (diagonal w).rank *
        ∏ i : Fin 4 with w i ≠ 0, χ (w i) := by
  let f := fun i (z : k) => ψ (a*w i*(z*z))
  rw [show (∑ x : Fin 4 → k, ψ (a * ∑ i, w i * (x i*x i))) =
      ∏ i : Fin 4, ∑ z : k, f i z from by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp [Fin.sum_univ_four,Fin.prod_univ_four, f, mul_add, mul_assoc,map_add_eq_mul]]
  rw [←Finset.prod_filter_mul_prod_filter_not _ (fun i => w i ≠ 0)]
  have hr : (diagonal w).rank = (Finset.univ.filter fun i => w i ≠ 0).card := by
    rw [rank_diagonal,Fintype.card_subtype]
  have hc : (Finset.univ.filter fun i => ¬w i ≠ 0).card = 4 - (diagonal w).rank := by
    rw [hr]
    have ht := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i : Fin 4 => w i ≠ 0)
    rw [Finset.card_univ,Fintype.card_fin] at ht
    omega
  rw [show (∏ i : Fin 4 with w i ≠ 0, ∑ z : k, f i z) =
    (χ a * gaussSum χ ψ) ^ (diagonal w).rank * ∏ i : Fin 4 with w i ≠ 0, χ (w i) from by
    rw [hr,←Finset.prod_const,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [show (∑ z : k, f i z) = _ from quadric_gauss_square h₂ ψ hψ _
      (mul_ne_zero ha (Finset.mem_filter.mp hi).2),map_mul]
    ring]
  rw [mul_comm,←mul_assoc,←hc,←Finset.prod_const]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  simp [f,not_ne_iff.mp (Finset.mem_filter.mp hi).2]


theorem quadric_gauss_sum (h₂ : ringChar k ≠ 2) (ψ : AddChar k ℂ) (hψ : ψ.IsPrimitive)
    (w : Fin 4 → k) (hr : 3 ≤ (diagonal w).rank) :
    (∑ a : k with a ≠ 0, ∑ x : Fin 4 → k, ψ (a * ∑ i, w i * (x i*x i))) =
      ((q:ℂ)-1) * q^2 * χ (diagonal w).det := by
  have h : (diagonal w).rank ≤ 4 := rank_le_width _
  have ha (a : k) (hna : a ≠ 0) : χ a ^ 2 = 1 := by
    rw [←map_pow]
    simp [MulChar.ringHomComp_apply,quadraticChar_sq_one' hna]
  rw [Finset.sum_congr rfl fun a h => quadric_gauss_product h₂ ψ hψ w a (Finset.mem_filter.mp h).2]
  rcases (show (diagonal w).rank = 3 ∨ (diagonal w).rank = 4 by omega) with h₃|h₄
  · have he : ∑ a : k with a ≠ 0, χ a = 0 := by
      rw [Finset.sum_subset (Finset.filter_subset (fun a : k => a ≠ 0) Finset.univ)
        (f:=fun a => χ a) (by intro a _ ha; simp at ha; simp [ha])]
      simp only [MulChar.ringHomComp_apply,←map_sum,quadraticChar_sum_zero h₂,map_zero]
    have hd : (diagonal w).det = 0 := by
      by_contra hn
      have hm := rank_mul_eq_right_of_det_ne_zero _ (1 : Matrix (Fin 4) (Fin 4) k) hn
      rw [mul_one,h₃,rank_one,Fintype.card_fin] at hm
      omega
    rw [hd,MulChar.map_zero,mul_zero,h₃]
    simp_rw [mul_pow]
    rw [←Finset.sum_mul,←Finset.mul_sum,←Finset.sum_mul,
      Finset.sum_congr rfl (g:=fun a => χ a) (fun a h => by
        rw [show 3 = 2+1 from rfl,pow_succ,ha a (Finset.mem_filter.mp h).2,one_mul]),
      he,zero_mul,mul_zero,zero_mul]
  · have he : ∀ i, w i ≠ 0 := by
      intro i hi
      rw [rank_diagonal] at h₄
      have hm := Fintype.card_subtype_lt (p:=fun j => w j ≠ 0) (x:=i) (not_not.mpr hi)
      rw [h₄,Fintype.card_fin] at hm
      omega
    rw [h₄,det_diagonal,map_prod]
    refine (Finset.sum_congr rfl (g:=fun _ => (q:ℂ)^2 * ∏ i, χ (w i)) ?_).trans ?_
    · intro a h
      rw [Nat.sub_self,pow_zero,one_mul,mul_pow,quadric_gauss_char h₂ ψ hψ,
        show χ a ^ 4 = 1 by rw [show 4 = 2*2 from rfl,pow_mul,ha _ (Finset.mem_filter.mp h).2,one_pow],
        one_mul]
      simp [he]
    · rw [Finset.sum_const,nsmul_eq_mul]
      have hc := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun a : k => a ≠ 0)
      rw [show (Finset.univ.filter fun a : k => ¬a ≠ 0) = {0} by ext a; simp,
        Finset.card_singleton,Finset.card_univ] at hc
      rw [show (Finset.univ.filter fun a : k => a ≠ 0).card = q-1 by omega,
        Nat.cast_sub (show 1 ≤ q from Fintype.card_pos),Nat.cast_one,mul_assoc]

end SelmerRank.HigherRecord

