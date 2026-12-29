import SelmerRank.HigherPencilChartDegree
import SelmerRank.HigherPencilMoment

/-! Distinct affine parameters determine the pencil from the two
singular matrices. The certificate gives a nonsingular third member. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F]

def pencilJoin (a b : F) (x y : Fin 9 → F) : Fin 20 → F :=
  let N := (b-a)⁻¹ • (pencilMatrix y - pencilMatrix x)
  quadricTensorCoefficients ![N,pencilMatrix x - a • N]

theorem pencil_join_eq (a b : F) (hab : a ≠ b) (x y : Fin 9 → F) :
    pencilAt (pencilJoin a b x y) a = pencilMatrix x ∧
      pencilAt (pencilJoin a b x y) b = pencilMatrix y := by
  let N := (b-a)⁻¹ • (pencilMatrix y - pencilMatrix x)
  have hN : N.IsSymm := by
    rw [IsSymm,show N = _ from rfl,transpose_smul,transpose_sub,
      (pencil_matrix_symm y).eq,(pencil_matrix_symm x).eq]
  have hm (i : Fin 2) : (![N,pencilMatrix x - a • N] i).transpose =
      ![N,pencilMatrix x - a • N] i := by
    fin_cases i
    · exact hN.eq
    · change (pencilMatrix x - a • N).transpose = pencilMatrix x - a • N
      rw [transpose_sub,transpose_smul,(pencil_matrix_symm x).eq,hN.eq]
  have he := quadricTensor_of_coefficients _ hm
  have h₁ : (quadricCoordinates (pencilJoin a b x y)).2 = pencilMatrix x - a • N := congrFun he 1
  have h₂ : (quadricCoordinates (pencilJoin a b x y)).1 = N := congrFun he 0
  rw [pencilAt,pencilAt,h₁,h₂,sub_add_cancel]
  have h₃ : (b-a) • N = pencilMatrix y - pencilMatrix x := by
    unfold N
    rw [smul_smul,mul_inv_cancel₀ (sub_ne_zero.mpr hab.symm),one_smul]
  rw [sub_smul] at h₃
  exact ⟨rfl,by rw [sub_add_eq_add_sub,add_sub_assoc,h₃,add_sub_cancel]⟩

theorem pencil_join_mid (h₂ : (2:F) ≠ 0) (a b : F) (hab : a ≠ b) (x y : Fin 9 → F)
    (h : pencilCertificate x y ≠ 0) :
    (pencilAt (pencilJoin a b x y) ((a+b)/2)).det ≠ 0 := by
  have hsum : (pencilMatrix x + pencilMatrix y).det ≠ 0 := right_ne_zero_of_mul h
  have he : (2:F) • pencilAt (pencilJoin a b x y) ((a+b)/2) = pencilMatrix x + pencilMatrix y := by
    rw [←(pencil_join_eq a b hab x y).1,←(pencil_join_eq a b hab x y).2]
    unfold pencilAt
    rw [smul_add,smul_smul,mul_div_cancel₀ _ h₂,add_smul,two_smul]
    abel
  rw [←he,det_smul] at hsum
  exact right_ne_zero_of_mul hsum


variable [Fintype F]

def pencilPairs (x : Fin 20 → F) : Finset (F × F) :=
  if ∃ a, (pencilAt x a).det ≠ 0 then
    ((pencilAffine x) ×ˢ (pencilAffine x)).filter (fun y => y.1 ≠ y.2)
  else ∅

theorem pencil_affine_le (h₂ : (2:F) ≠ 0) (x : Fin 20 → F) (ha : ∃ a, (pencilAt x a).det ≠ 0) :
    (pencilAffine x).card ≤ 4 := by
  let f := resolvent x
  have he (a : F) : f.affinePolynomial.eval a = 16 * (pencilAt x a).det := by
    rw [BinaryQuartic.affinePolynomial_eval]
    unfold f resolvent
    rw [quadricResolventQuartic_eval,quadricResolvent,one_smul,add_comm]
    rfl
  have hn : (16:F) ≠ 0 := by rw [show (16:F) = 2^4 by norm_num]; exact pow_ne_zero _ h₂
  have h₀ : f.affinePolynomial ≠ 0 := by
    obtain ⟨a,ha⟩ := ha
    intro h
    exact (mul_ne_zero hn ha) ((he a).symm.trans (by rw [h,Polynomial.eval_zero]))
  refine (Polynomial.card_le_degree_of_subset_roots (p:=f.affinePolynomial) (Z:=pencilAffine x)
    (fun a ha' => ?_)).trans f.affinePolynomial_degree_le
  rw [Polynomial.mem_roots h₀,Polynomial.IsRoot,he,(Finset.mem_filter.mp ha').2,mul_zero]

theorem pencil_pairs_upper (h₂ : (2:F) ≠ 0) (x : Fin 20 → F) :
    4 * (if (pencilAffine x).Nonempty then 1 else 0) + (pencilPairs x).card ≤ 4 * (pencilAffine x).card := by
  let T := pencilAffine x
  have h (u : Finset F) : ((u ×ˢ u).filter (fun y => y.1 ≠ y.2)).card ≤ u.card * (u.card-1) := by
    have h' : u.card ≤ ((u ×ˢ u).filter (fun y => ¬y.1 ≠ y.2)).card := by
      let f (a : F) := (a,a)
      have hi : Function.Injective f := fun _ _ e => congrArg Prod.fst e
      rw [←Finset.card_image_of_injective u hi]
      apply Finset.card_le_card
      intro y hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,ha⟩,by simp [f]⟩
    have he := Finset.card_filter_add_card_filter_not (s:=u ×ˢ u) (fun y => y.1 ≠ y.2)
    rw [Finset.card_product] at he
    rw [Nat.mul_sub,Nat.mul_one]
    exact Nat.le_sub_of_add_le ((Nat.add_le_add_left h' _).trans he.le)
  by_cases he : T.Nonempty
  · rw [ite_eq_left he]
    have hpos := Finset.card_pos.mpr he
    unfold pencilPairs
    split
    · rename_i ha
      have hle := pencil_affine_le h₂ x ha
      refine (Nat.add_le_add_left (h T) _).trans ?_
      change 4 * 1 + (pencilAffine x).card * ((pencilAffine x).card-1) ≤ _
      interval_cases (pencilAffine x).card <;> norm_num
    · rw [Finset.card_empty,add_zero]
      exact Nat.mul_le_mul_left _ hpos
  · have hz := Finset.not_nonempty_iff_eq_empty.mp he
    rw [ite_eq_right he]
    simp [pencilPairs,show pencilAffine x = ∅ from hz]


theorem pencil_pairs_lower (h₂ : (2:F) ≠ 0) (a b : F) (hab : a ≠ b) :
    Fintype.card F ^ 18 - 18*Fintype.card F ^ 17 ≤
      (Finset.univ.filter fun x : Fin 20 → F => (a,b) ∈ pencilPairs x).card := by
  let X (z : Fin 18 → F) := fun i : Fin 9 => z (Fin.castAdd 9 i)
  let Y (z : Fin 18 → F) := fun i : Fin 9 => z (Fin.natAdd 9 i)
  let T := Finset.univ.filter fun z : Fin 18 → F => pencilCertificate (X z) (Y z) ≠ 0
  let f (z : Fin 18 → F) := pencilJoin a b (X z) (Y z)
  have hi : Set.InjOn f (T : Set (Fin 18 → F)) := by
    intro z hz w _ he
    have h := (Finset.mem_filter.mp hz).2
    have h₁ := pencil_matrix_inj (X z) (X w) (left_ne_zero_of_mul (left_ne_zero_of_mul h))
      ((pencil_join_eq a b hab _ _).1.symm.trans ((congrArg (fun u => pencilAt u a) he).trans
        (pencil_join_eq a b hab _ _).1))
    have h₂' := pencil_matrix_inj (Y z) (Y w) (right_ne_zero_of_mul (left_ne_zero_of_mul h))
      ((pencil_join_eq a b hab _ _).2.symm.trans ((congrArg (fun u => pencilAt u b) he).trans
        (pencil_join_eq a b hab _ _).2))
    funext i
    refine Fin.addCases (m:=9) (n:=9) (fun j => congrFun h₁ j) (fun j => congrFun h₂' j) i
  refine (pencil_certificate_card h₂).trans ?_
  change T.card ≤ _
  rw [←Finset.card_image_iff.mpr hi]
  apply Finset.card_le_card
  intro u hu
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
  have hc := (Finset.mem_filter.mp hz).2
  have he := pencil_join_eq a b hab (X z) (Y z)
  have hm := pencil_join_mid h₂ a b hab (X z) (Y z) hc
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [pencilPairs,ite_eq_left ⟨_,hm⟩]
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he.1,pencil_matrix_singular]⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he.2,pencil_matrix_singular]⟩⟩,hab⟩


theorem pencil_second_moment (h₂ : (2:F) ≠ 0) :
    Fintype.card F * (Fintype.card F-1) * (Fintype.card F^18 - 18*Fintype.card F^17) ≤
      ∑ x : Fin 20 → F, (pencilPairs x).card := by
  let P (x : Fin 20 → F) (a : F × F) := if a ∈ pencilPairs x then (1:ℕ) else 0
  have h (x) : (pencilPairs x).card = ∑ a, P x a := by simp [P]
  simp_rw [h]
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  rw [mul_assoc,←smul_eq_mul,←Finset.card_univ,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro a _
  have he := Finset.card_erase_of_mem (Finset.mem_univ a)
  rw [←he,←smul_eq_mul,←Finset.sum_const]
  simp only [Finset.card_univ]
  refine (Finset.sum_le_sum fun b hb => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset _ _) (fun _ _ _ => Nat.zero_le _))
  simpa [P] using pencil_pairs_lower h₂ a b (Finset.mem_erase.mp hb).1.symm

end SelmerRank.HigherRecord
