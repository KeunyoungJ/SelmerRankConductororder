import SelmerRank.HigherQuadricGauss

/-! Counting vectors at common zeros of two quadrics by summing character
values along the projective pencil. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix AddChar
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k : Type} [Field k] [Fintype k]
local notation "χ" => (MulChar.ringHomComp (quadraticChar k) (Int.castRingHom ℂ))
local notation "q" => Fintype.card k

theorem quadric_fourier (h₂ : 2 ≠ (0:k)) (hc : ringChar k ≠ 2)
    (ψ : AddChar k ℂ) (hψ : ψ.IsPrimitive) (M : Matrix (Fin 4) (Fin 4) k)
    (hM : M.transpose = M) (hr : 3 ≤ M.rank) :
    (∑ a : k with a ≠ 0, ∑ x : Fin 4 → k, ψ (a * (x ⬝ᵥ (M *ᵥ x)))) =
      ((q:ℂ)-1) * q^2 * χ M.det := by
  obtain ⟨w,e,he,hr',hd⟩ := quadric_diagonal h₂ M hM
  rw [←show χ (diagonal w).det = χ M.det from congrArg (Int.castRingHom ℂ) hd]
  apply Eq.trans _ (quadric_gauss_sum hc ψ hψ w (hr'.symm ▸ hr))
  apply Finset.sum_congr rfl
  intro a _
  refine Fintype.sum_equiv e.symm _ _ (fun x => ?_)
  rw [←he]
  simp

theorem pencil_fourier (h₂ : 2 ≠ (0:k)) (hc : ringChar k ≠ 2)
    (ψ : AddChar k ℂ) (hψ : ψ.IsPrimitive) (Q P : Matrix (Fin 4) (Fin 4) k)
    (hQ : Q.transpose = Q) (hP : P.transpose = P)
    (hr : ∀ a : k, 3 ≤ (Q+a • P).rank) (hp : 3 ≤ P.rank) :
    (∑ a : k, ∑ b : k, ∑ x : Fin 4 → k, ψ (a*(x ⬝ᵥ (Q *ᵥ x)) + b*(x ⬝ᵥ (P *ᵥ x)))) =
      (q:ℂ)^4 + ((q:ℂ)-1)*q^2*(χ P.det + ∑ t : k, χ (Q+t • P).det) := by
  let f := fun a b => ∑ x : Fin 4 → k, ψ (a*(x ⬝ᵥ (Q *ᵥ x)) + b*(x ⬝ᵥ (P *ᵥ x)))
  change (∑ a, ∑ b, f a b) = _
  have h (a : k) (ha : a ≠ 0) : (∑ b, f a b) =
      ∑ t : k, ∑ x : Fin 4 → k, ψ (a * (x ⬝ᵥ ((Q+t • P) *ᵥ x))) := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha).symm _ _ (fun b => ?_)
    simp only [f,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_add,←mul_assoc,show a * (Equiv.mulLeft₀ a ha).symm b = b from
      (Equiv.mulLeft₀ a ha).apply_symm_apply b]
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ (0:k))]
  have he : (∑ b, f 0 b) = (q:ℂ)^4 + ((q:ℂ)-1)*q^2*χ P.det := by
    rw [←Finset.add_sum_erase _ _ (Finset.mem_univ (0:k))]
    simp only [f,zero_mul,zero_add]
    rw [show Finset.univ.erase (0:k) = Finset.univ.filter (fun a : k => a ≠ 0) by ext; simp,
      quadric_fourier h₂ hc ψ hψ P hP hp]
    simp
  rw [he,Finset.sum_congr rfl (fun a ha => h a (Finset.mem_erase.mp ha).1),
    Finset.sum_comm,show Finset.univ.erase (0:k) = Finset.univ.filter (fun a : k => a ≠ 0) by ext; simp]
  have hQP (t : k) : (Q+t • P).transpose = Q+t • P := by rw [transpose_add,transpose_smul,hQ,hP]
  simp_rw [fun t => quadric_fourier h₂ hc ψ hψ _ (hQP t) (hr t)]
  rw [←Finset.mul_sum,mul_add,add_assoc]


def commonZeros (Q P : Matrix (Fin 4) (Fin 4) k) : Finset (Fin 4 → k) :=
  Finset.univ.filter (fun x => x ⬝ᵥ (Q *ᵥ x) = 0 ∧ x ⬝ᵥ (P *ᵥ x) = 0)

theorem pencil_zeros (h₂ : 2 ≠ (0:k)) (hc : ringChar k ≠ 2)
    (Q P : Matrix (Fin 4) (Fin 4) k) (hQ : Q.transpose = Q) (hP : P.transpose = P)
    (hr : ∀ a : k, 3 ≤ (Q+a • P).rank) (hp : 3 ≤ P.rank) :
    ((commonZeros Q P).card:ℤ) = (q:ℤ)^2 + ((q:ℤ)-1) *
      (quadraticChar k P.det + ∑ t : k, quadraticChar k (Q+t • P).det) := by
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have hψ := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k
  have h := pencil_fourier h₂ hc ψ hψ Q P hQ hP hr hp
  rw [show (∑ a : k, ∑ b : k, ∑ x : Fin 4 → k, ψ (a*(x ⬝ᵥ (Q *ᵥ x)) + b*(x ⬝ᵥ (P *ᵥ x)))) =
    ∑ x : Fin 4 → k, ∑ a : k, ∑ b : k, ψ (a*(x ⬝ᵥ (Q *ᵥ x)) + b*(x ⬝ᵥ (P *ᵥ x))) from by
      simp_rw [Finset.sum_comm (s:=Finset.univ (α:=k)) (t:=Finset.univ (α:=Fin 4 → k))]
      ] at h
  have hm (x : Fin 4 → k) :
      (∑ a : k, ∑ b : k, ψ (a*(x ⬝ᵥ (Q *ᵥ x)) + b*(x ⬝ᵥ (P *ᵥ x)))) =
        if x ⬝ᵥ (Q *ᵥ x) = 0 ∧ x ⬝ᵥ (P *ᵥ x) = 0 then (q:ℂ)^2 else 0 := by
    simp_rw [map_add_eq_mul,←Finset.mul_sum,←Finset.sum_mul]
    rw [sum_mulShift _ hψ,sum_mulShift _ hψ]
    by_cases hq : x ⬝ᵥ (Q *ᵥ x) = 0 <;> by_cases hp : x ⬝ᵥ (P *ᵥ x) = 0 <;>
      simp [hq,hp,pow_two]
  simp_rw [hm,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at h
  change ((commonZeros Q P).card:ℂ) * (q:ℂ)^2 = _ at h
  apply Int.cast_injective (α:=ℂ)
  push_cast
  apply mul_right_cancel₀ (pow_ne_zero 2 (show (q:ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero))
  simp only [MulChar.ringHomComp_apply] at h
  linear_combination h

end SelmerRank.HigherRecord

