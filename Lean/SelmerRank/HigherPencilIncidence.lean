import SelmerRank.RepresentationMatrixSpan

/-! Count singular symmetric four-by-four matrices by the incidence of
a nonzero kernel vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F]

def symmetric4 (x : Fin 10 → F) : Matrix (Fin 4) (Fin 4) F :=
  !![x 0,x 1,x 2,x 3; x 1,x 4,x 5,x 6; x 2,x 5,x 7,x 8; x 3,x 6,x 8,x 9]

def symmetric4Coeffs (A : Matrix (Fin 4) (Fin 4) F) : Fin 10 → F :=
  ![A 0 0,A 0 1,A 0 2,A 0 3,A 1 1,A 1 2,A 1 3,A 2 2,A 2 3,A 3 3]

omit [Field F] in
theorem symmetric4_inj : Function.Injective (symmetric4 (F:=F)) := by
  apply Function.LeftInverse.injective (g:=symmetric4Coeffs)
  intro x
  funext i
  fin_cases i <;> rfl

omit [Field F] in
theorem symmetric4_of_symm (A : Matrix (Fin 4) (Fin 4) F) (h : A.IsSymm) :
    symmetric4 (symmetric4Coeffs A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact h.apply _ _

def symmetricEval (v : Fin 4 → F) : (Fin 10 → F) →+ (Fin 4 → F) where
  toFun x := symmetric4 x *ᵥ v
  map_zero' := by rw [show symmetric4 (0 : Fin 10 → F) = 0 from by ext i j; fin_cases i <;> fin_cases j <;> rfl,zero_mulVec]
  map_add' x y := by
    rw [show symmetric4 (x+y) = symmetric4 x + symmetric4 y from by ext i j; fin_cases i <;> fin_cases j <;> rfl,add_mulVec]

theorem symmetric_eval_surjective (v : Fin 4 → F) (hv : v ≠ 0) :
    Function.Surjective (symmetricEval v) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  let w : Fin 4 → F := Pi.single i (v i)⁻¹
  have hw : w ⬝ᵥ v = 1 := by rw [show w = _ from rfl,single_dotProduct,inv_mul_cancel₀ hi]
  intro x
  let A := vecMulVec x w + vecMulVec w x - (x ⬝ᵥ v) • vecMulVec w w
  have hA : A.IsSymm := by
    apply IsSymm.ext
    intro j k
    simp [A,vecMulVec]
    ring
  refine ⟨symmetric4Coeffs A,?_⟩
  change symmetric4 (symmetric4Coeffs A) *ᵥ v = x
  rw [symmetric4_of_symm A hA]
  simp [A,sub_mulVec,add_mulVec,smul_mulVec,vecMulVec_mulVec,hw]


variable [Fintype F]

theorem symmetric_kernel_card (v : Fin 4 → F) (hv : v ≠ 0) :
    (Finset.univ.filter fun x => symmetric4 x *ᵥ v = 0).card = Fintype.card F ^ 6 := by
  have h := AddSubgroup.card_ker_mul_card_of_surjective (f:=symmetricEval v) (symmetric_eval_surjective v hv)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin,show Fintype.card F ^ 10 = Fintype.card F ^ 6 * Fintype.card F ^ 4 from pow_add _ 6 4] at h
  have hk := Nat.eq_of_mul_eq_mul_right (pow_pos Fintype.card_pos 4) h
  exact (Fintype.card_subtype _).symm.trans hk

theorem symmetric_nonzero_card (x : Fin 10 → F) (hx : (symmetric4 x).det = 0) :
    Fintype.card F - 1 ≤
      (Finset.univ.filter fun v : Fin 4 → F => v ≠ 0 ∧ symmetric4 x *ᵥ v = 0).card := by
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hx
  let f : F → (Fin 4 → F) := fun a => a • v
  have hi : Function.Injective f := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact fun _ _ h => mul_right_cancel₀ hi (congrFun h i)
  rw [←Finset.card_univ,←Finset.card_erase_of_mem (Finset.mem_univ (0:F)),← Finset.card_image_of_injective _ hi]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,smul_ne_zero (Finset.mem_erase.mp ha).1 hv,
    by rw [show f a = a • v from rfl,mulVec_smul,he,smul_zero]⟩


theorem symmetric_singular_card :
    (Finset.univ.filter fun x : Fin 10 → F => (symmetric4 x).det = 0).card ≤
      Fintype.card F ^ 6 * (Fintype.card F ^ 3 + Fintype.card F ^ 2 + Fintype.card F + 1) := by
  let q := Fintype.card F
  let T := Finset.univ.filter fun x : Fin 10 → F => (symmetric4 x).det = 0
  let V := Finset.univ.erase (0 : Fin 4 → F)
  have hv : V.card = q^4-1 := by simp [V,q]
  have h : T.card * (q-1) ≤ (q^4-1) * q^6 := by
    calc
      _ ≤ ∑ x : Fin 10 → F, (Finset.univ.filter fun v : Fin 4 → F =>
          v ≠ 0 ∧ symmetric4 x *ᵥ v = 0).card := by
        rw [←smul_eq_mul,←Finset.sum_const]
        refine (Finset.sum_le_sum fun x hx => symmetric_nonzero_card x (Finset.mem_filter.mp hx).2).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = ∑ v ∈ V, (Finset.univ.filter fun x => symmetric4 x *ᵥ v = 0).card := by
        let P (x : Fin 10 → F) (v : Fin 4 → F) := if v ≠ 0 ∧ symmetric4 x *ᵥ v = 0 then 1 else (0:ℕ)
        have ht (x : Fin 10 → F) : (Finset.univ.filter fun v : Fin 4 → F =>
            v ≠ 0 ∧ symmetric4 x *ᵥ v = 0).card = ∑ v, P x v := by simp [P]
        simp_rw [ht]
        rw [Finset.sum_comm]
        have ht' : V = Finset.univ.filter (fun v => v ≠ 0) := by ext v; simp [V]
        rw [ht',Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : v ≠ 0 <;> simp [P,hv]
      _ = _ := by
        rw [←hv,←smul_eq_mul,←Finset.sum_const]
        exact Finset.sum_congr rfl fun v hv => symmetric_kernel_card v (Finset.mem_erase.mp hv).1
  have hq : 1 < q := Fintype.one_lt_card
  have hq' : 0 < q-1 := by omega
  apply le_of_mul_le_mul_right _ hq'
  change T.card * (q-1) ≤ q^6*(q^3+q^2+q+1)*(q-1)
  have he : q^4-1 = (q^3+q^2+q+1)*(q-1) := by
    apply Nat.sub_eq_of_eq_add
    rw [Nat.mul_sub,Nat.mul_one]
    have hp : (q^3+q^2+q+1)*q = q^4 + (q^3+q^2+q+1) - 1 := by
      apply Nat.eq_sub_of_add_eq
      ring
    rw [hp]
    have hq₄ : 1 ≤ q^4 := Nat.one_le_pow _ _ (by omega)
    omega
  rw [he] at h
  exact h.trans_eq (by ring)

end SelmerRank.HigherRecord
