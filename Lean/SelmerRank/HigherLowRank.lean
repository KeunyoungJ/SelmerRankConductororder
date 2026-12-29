import SelmerRank.HigherLowRow
import SelmerRank.QuadricSquarefreeWitness
import SelmerRank.QuarticSmoothChartRoots

/-! A pencil member of rank at most two has a double root in the
determinant polynomial. Use two independent row combinations. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Matrix Polynomial
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F]

theorem low_rank_rows (M : Matrix (Fin 4) (Fin 4) F) (h : M.rank ≤ 2) :
    ∃ V : Matrix (Fin 4) (Fin 4) F, IsUnit V.det ∧ ∀ j,
      (V*M) 0 j = 0 ∧ (V*M) 1 j = 0 := by
  obtain ⟨V,U,e,hV,hU,he⟩ := Matrix.exists_rank_normal_form M
  let a : Fin (Fintype.card (Fin 4)-M.rank) := ⟨0,by rw [Fintype.card_fin]; omega⟩
  let b : Fin (Fintype.card (Fin 4)-M.rank) := ⟨1,by rw [Fintype.card_fin]; omega⟩
  let i := e.symm (Sum.inr a)
  let j := e.symm (Sum.inr b)
  have hij : i ≠ j := fun h => (show (0:ℕ) ≠ 1 by decide)
    (congrArg Fin.val (Sum.inr.inj (e.symm.injective h)))
  let τ := Equiv.swap 0 i
  let σ := (Equiv.swap 1 (τ.symm j)).trans τ
  have hs : σ 0 = i ∧ σ 1 = j := by
    have h₀ : τ.symm j ≠ 0 := fun h => hij (by rw [←show τ 0 = i by simp [τ],←h,Equiv.apply_symm_apply])
    constructor
    · rw [show σ = _ from rfl,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 4) ≠ 1) h₀.symm]
      simp [τ]
    · rw [show σ = _ from rfl,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.apply_symm_apply]
  have hz (r : Fin 4) (hr : r = i ∨ r = j) (k : Fin 4) : (V*M) r k = 0 := by
    have h' : ∀ l, (V*M*U) r l = 0 := by
      intro l
      rw [he,submatrix_apply]
      rcases hr with rfl|rfl
      · rw [show e i = Sum.inr a from e.apply_symm_apply _]
        cases e l <;> simp
      · rw [show e j = Sum.inr b from e.apply_symm_apply _]
        cases e l <;> simp
    have h'' : (V*M*U*U⁻¹) r k = 0 := by simp [Matrix.mul_apply,h']
    rw [mul_assoc,mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det _).mp hU),mul_one] at h''
    exact h''
  refine ⟨V.submatrix σ id,?_,fun k => ?_⟩
  · rw [Matrix.det_permute]
    exact ((Equiv.Perm.sign σ).isUnit.map (Int.castRingHom F)).mul ((Matrix.isUnit_iff_isUnit_det _).mp hV)
  · simp only [Matrix.mul_apply,submatrix_apply,id_eq,hs.1,hs.2]
    exact ⟨hz i (Or.inl rfl) k,hz j (Or.inr rfl) k⟩

theorem low_rank_factor (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0) (V M N : Matrix (Fin 4) (Fin 4) F) :
    quadricResolventQuartic (V*M) (V*N) = (quadricResolventQuartic M N).scaleCoeffs V.det := by
  apply binaryQuartic_eq_of_eval_eq_domain h₂ h₃
  intro x y
  rw [BinaryQuartic.scaleCoeffs_eval,quadricResolventQuartic_eval,quadricResolventQuartic_eval,
    quadricResolvent,quadricResolvent,←mul_smul_comm,←mul_smul_comm,←mul_add,det_mul]
  ring

theorem low_rank_double (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0) (M N : Matrix (Fin 4) (Fin 4) F) (h : M.rank ≤ 2) :
    (quadricResolventQuartic M N).a₀ = 0 ∧ (quadricResolventQuartic M N).a₁ = 0 := by
  obtain ⟨V,hV,he⟩ := low_rank_rows M h
  let f := quadricResolventQuartic (V*M) (V*N)
  have h₀ : f.a₀ = 0 := quadricForbidden_row _ _ (fun j => (he j).1)
  have h₁ : f.a₁ = 0 := by
    change 16*(∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ:ℤ):F) *
      ((fourLinearQuartic (fun i => (V*M) (σ i) i) (fun i => (V*N) (σ i) i)).a₁)) = 0
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro σ _
    let a := fun i => (V*M) (σ i) i
    let b := fun i => (V*N) (σ i) i
    have hzero (i j : Fin 4) (hz : i ≠ j) (ha : a i = 0) (hb : a j = 0) :
        (fourLinearQuartic a b).a₁ = 0 := by
      fin_cases i <;> fin_cases j
      all_goals norm_num at ha hb hz
      all_goals simp [fourLinearQuartic,ha,hb]
    apply mul_eq_zero_of_right
    apply hzero (σ.symm 0) (σ.symm 1) (σ.symm.injective.ne (by decide))
    · change (V*M) (σ (σ.symm 0)) (σ.symm 0) = 0; rw [Equiv.apply_symm_apply]; exact (he _).1
    · change (V*M) (σ (σ.symm 1)) (σ.symm 1) = 0; rw [Equiv.apply_symm_apply]; exact (he _).2
  rw [show f = _ from low_rank_factor h₂ h₃ V M N] at h₀
  rw [show f = _ from low_rank_factor h₂ h₃ V M N] at h₁
  exact ⟨(mul_eq_zero.mp h₀).resolve_left hV.ne_zero,(mul_eq_zero.mp h₁).resolve_left hV.ne_zero⟩

theorem low_rank_affine (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    (Q P : Matrix (Fin 4) (Fin 4) F) (t : F) (h : (t • Q + P).rank ≤ 2) :
    (quadricResolventQuartic Q P).affinePolynomial.eval t = 0 ∧
      (quadricResolventQuartic Q P).affinePolynomial.derivative.eval t = 0 := by
  let f := quadricResolventQuartic Q P
  have he : quadricResolventQuartic (t • Q + P) Q = (f.translate t).reverse := by
    apply binaryQuartic_eq_of_eval_eq_domain h₂ h₃
    intro x y
    rw [BinaryQuartic.reverse_eval,BinaryQuartic.translate,BinaryQuartic.substitute_eval,
      show f = _ from rfl,quadricResolventQuartic_eval,quadricResolventQuartic_eval]
    unfold quadricResolvent
    congr 2
    ext i j
    simp [smul_eq_mul]
    ring
  obtain ⟨h₀,h₁⟩ := low_rank_double h₂ h₃ _ Q h
  rw [he] at h₀ h₁
  exact ⟨(f.translate_a4 t).symm.trans h₀,(f.translate_a3 t).symm.trans h₁⟩

theorem low_rank_translate (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0) (Q P : Matrix (Fin 4) (Fin 4) F)
    (t : F) (h : (t • Q + P).rank ≤ 2) :
    (quadricResolventQuartic Q P).discInvariant = 0 := by
  let f := quadricResolventQuartic Q P
  obtain ⟨h₀,h₁⟩ := low_rank_affine h₂ h₃ Q P t h
  rw [←f.translate_discInvariant t]
  exact (f.translate t).discInvariant_zero_of_double_root ((f.translate_a3 t).trans h₁) ((f.translate_a4 t).trans h₀)

end SelmerRank.HigherRecord
