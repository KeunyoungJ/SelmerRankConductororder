import SelmerRank.QuadricTorusStability
import SelmerRank.QuarticProjectiveInvolution
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! Diagonalization of a regular symmetric pencil over an algebraically
closed field. The determinant quartic supplies the four distinct roots. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Matrix
open scoped Classical MatrixGroups
namespace SelmerRank.QuadricPencil
variable {F : Type} [Field F] [CharZero F]
abbrev Mat (F : Type) := Matrix (Fin 4) (Fin 4) F

omit [CharZero F] in
theorem diagonalize (T : Mat F) (x : Fin 4 → F) (hi : Function.Injective x)
    (hx : ∀ i, T.charpoly.IsRoot (x i)) :
    ∃ U : GL (Fin 4) F, T * U.val = U.val * diagonal x := by
  have he (i : Fin 4) : Module.End.HasEigenvalue (Matrix.toLin' T) (x i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin']
    exact hx i
  choose v hv using fun i => (he i).exists_hasEigenvector
  have hl := Module.End.eigenvectors_linearIndependent' (Matrix.toLin' T) x hi v hv
  let U : Mat F := Matrix.of fun i j => v j i
  have hd : U.det ≠ 0 := by
    intro hz
    obtain ⟨c,hc,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hsum : ∑ j, c j • v j = 0 := by
      funext i
      simpa [U,Matrix.mulVec,dotProduct,mul_comm] using congrFun he i
    exact hc (funext (Fintype.linearIndependent_iff.mp hl _ hsum))
  refine ⟨GeneralLinearGroup.mkOfDetNeZero U hd,?_⟩
  change T * U = U * diagonal x
  ext i j
  rw [Matrix.mul_diagonal,mul_comm (U i j)]
  exact congrFun (hv j).apply_eq_smul i

theorem invertible_combination (Q P : Mat F) (hd : (quadricResolventQuartic Q P).discInvariant ≠ 0) :
    ∃ t : F, (Q + t • P).det ≠ 0 := by
  let f := quadricResolventQuartic Q P
  by_contra! h
  have he : ∀ t : F, f.eval 1 t = 0 := by
    intro t
    rw [show f = quadricResolventQuartic Q P from rfl,quadricResolventQuartic_eval,quadricResolvent,one_smul,h,mul_zero]
  let zeroForm : BinaryQuartic F := ⟨0,0,0,0,0⟩
  have hf : f = zeroForm := by
    apply BinaryQuartic.eq_of_eval_eq
    intro x y
    by_cases hx : x = 0
    · subst x
      have hv : f.a₄ = 0 := by
        have h₀ := he 0
        have h₁ := he 1
        have h₂ := he (-1)
        have h₃ := he 2
        have h₄ := he (-2)
        simp [BinaryQuartic.eval] at h₀ h₁ h₂ h₃ h₄
        linear_combination (h₃+h₄-4*h₁-4*h₂+6*h₀)/24
      simp [BinaryQuartic.eval,hv,zeroForm]
    · have hy := f.eval_smul x 1 (y/x)
      rw [mul_one,mul_div_cancel₀ _ hx,he,mul_zero] at hy
      simpa [BinaryQuartic.eval,zeroForm] using hy
  exact hd (by rw [show quadricResolventQuartic Q P = f from rfl,hf]; simp [zeroForm,BinaryQuartic.discInvariant,
    BinaryQuartic.I,BinaryQuartic.J])

theorem roots [IsAlgClosed F] (f : BinaryQuartic F) (hf : f.nonsingular) (ha : f.a₀ ≠ 0) :
    ∃ x : Fin 4 → F, Function.Injective x ∧ ∀ i, f.eval (x i) 1 = 0 := by
  obtain ⟨hfin,hc⟩ := f.projectiveRoots_card hf
  let := hfin
  let e := Finite.equivFinOfCardEq hc
  have h (p : f.projectiveRoots) : ∃ t : F, projectiveAffine t = p.val := by
    rcases projectivePoint_eq_infinity_or_affine p.val with he | ⟨z,hz⟩
    · exact (ha ((f.mem_projectiveRoots_infinity).mp (he ▸ p.property))).elim
    · exact ⟨z,hz.symm⟩
  choose t ht using fun i => h (e.symm i)
  refine ⟨t,?_,fun i => (f.mem_projectiveRoots_affine _).mp ((ht i).symm ▸ (e.symm i).property)⟩
  intro i j he
  exact e.symm.injective (Subtype.ext ((ht i).symm.trans ((congrArg _ he).trans (ht j))))

theorem regular [IsAlgClosed F] (Q P : Mat F) (hd : (quadricResolventQuartic Q P).discInvariant ≠ 0) :
    ∃ (t : F) (U : GL (Fin 4) F) (z : Fin 4 → F), Function.Injective z ∧
      (Q + t • P).det ≠ 0 ∧
      (Q+t • P)⁻¹ * P * U.val = U.val * diagonal z := by
  obtain ⟨t,ht⟩ := invertible_combination Q P hd
  let M := Q + t • P
  let f := quadricResolventQuartic M P
  let g : Matrix (Fin 2) (Fin 2) F := !![1,t;0,1]
  have hg : g.det = 1 := by simp [g,det_fin_two]
  have he := quadricPairTransform_resolvent Q P g 1 (by simp [hg])
  have htr : quadricPairTransform Q P g 1 = (M,P) := by simp [quadricPairTransform,g,M]
  rw [htr] at he
  have hf : f.nonsingular := by
    rw [show f = _ from he]
    exact ((quadricResolventQuartic Q P).normalized_transform g.transpose (by rw [det_transpose,hg]; exact one_ne_zero)).2.2.mpr hd
  have ha : f.a₀ ≠ 0 := by
    have hv := quadricResolventQuartic_eval M P 1 0
    simp [quadricResolvent,BinaryQuartic.eval] at hv
    exact hv.trans_ne (mul_ne_zero (by norm_num) ht)
  obtain ⟨x,hi,hx⟩ := roots f hf ha
  have hj : Function.Injective (fun i => -x i) := fun i j e => hi (neg_injective e)
  have hroot (i : Fin 4) : (M⁻¹ * P).charpoly.IsRoot (-x i) := by
    have e := hx i
    rw [show f = quadricResolventQuartic M P from rfl,quadricResolventQuartic_eval,quadricResolvent,
      one_smul] at e
    have hzero := (mul_eq_zero.mp e).resolve_left (by norm_num)
    rw [Polynomial.IsRoot,eval_charpoly]
    have hm : M * (diagonal (fun _ => -x i) - M⁻¹ * P) = -(x i • M + P) := by
      rw [mul_sub,← mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht),one_mul]
      ext j k
      simp [mul_diagonal]
      ring
    change (diagonal (fun _ => -x i) - M⁻¹ * P).det = 0
    exact (mul_eq_zero.mp (show M.det * (diagonal (fun _ => -x i) - M⁻¹ * P).det = 0 by
      rw [← det_mul,hm,det_neg,hzero,mul_zero])).resolve_left ht
  obtain ⟨U,hU⟩ := diagonalize _ _ hj hroot
  exact ⟨t,U,_,hj,ht,hU⟩

omit [CharZero F] in
theorem diagonal_eq {T : Mat F} {z : Fin 4 → F} (hz : Function.Injective z)
    (h : T * diagonal z = diagonal z * T) : T = diagonal (fun i => T i i) := by
  ext i j
  by_cases he : i=j
  · subst j
    simp
  · rw [diagonal_apply_ne _ he]
    have hh := congrFun (congrFun h i) j
    rw [mul_diagonal,diagonal_mul,mul_comm (z i)] at hh
    by_contra ht
    exact he ((hz (mul_left_cancel₀ ht hh)).symm)

omit [CharZero F] in
theorem diagonal_form (M P : Mat F) (hM : M.transpose = M) (hP : P.transpose = P)
    (hm : M.det ≠ 0) (U : GL (Fin 4) F) (z : Fin 4 → F) (hz : Function.Injective z)
    (hu : M⁻¹ * P * U.val = U.val * diagonal z) :
    U.val.transpose * M * U.val = diagonal (fun i => (U.val.transpose * M * U.val) i i) := by
  have he : P * U.val = M * U.val * diagonal z := by
    rw [mul_assoc,←hu,←mul_assoc,←mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm),one_mul]
  have hs : U.val.transpose * M * U.val * diagonal z = U.val.transpose * P * U.val := by
    rw [mul_assoc, mul_assoc, ←mul_assoc M, ←he, ←mul_assoc]
  have hr := congrArg Matrix.transpose hs
  simp only [transpose_mul,diagonal_transpose,transpose_transpose,hP,hM] at hr
  apply diagonal_eq hz
  rw [hs]
  simpa only [mul_assoc] using hr.symm

omit [CharZero F] in
theorem change_commute (M P : Mat F) (hm : M.det ≠ 0) (H : GL (Fin 4) F)
    (r : F) (hM : H.val.transpose * M * H.val = r • M)
    (hP : H.val.transpose * P * H.val = r • P) :
    M⁻¹ * P * H.val = H.val * (M⁻¹ * P) := by
  have hh : (H.val.transpose * M).det ≠ 0 := by rw [det_mul,det_transpose]; exact mul_ne_zero H.det_ne_zero hm
  have he : (H.val.transpose * M) * (M⁻¹ * P * H.val) =
      (H.val.transpose * M) * (H.val * (M⁻¹ * P)) := by
    rw [mul_assoc,← mul_assoc M,←mul_assoc M,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm),
      one_mul,← mul_assoc H.val.transpose P,hP,←mul_assoc,hM,
      smul_mul_assoc,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hm)]
  have e := congrArg ((H.val.transpose * M)⁻¹ * ·) he
  rw [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hh),
    nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hh)] at e
  exact e

omit [CharZero F] in
theorem diagonal_signs (U H : GL (Fin 4) F) (M : Mat F) (hm : M.det ≠ 0)
    (r : F) (hr : r ≠ 0) (hM : H.val.transpose * M * H.val = r • M)
    (hS : U.val.transpose * M * U.val =
      diagonal (fun i => (U.val.transpose * M * U.val) i i))
    (z : Fin 4 → F) (hz : Function.Injective z)
    (hc : (U⁻¹ * H * U).val * diagonal z = diagonal z * (U⁻¹ * H * U).val) :
    ∃ (b : Fin 4 → Bool) (c : F), c ≠ 0 ∧
      H.val = c • (U.val * diagonal (fun i => if b i then 1 else -1) * (U⁻¹).val) := by
  let A := U⁻¹ * H * U
  let d := fun i => A.val i i
  have hd : A.val = diagonal d := diagonal_eq hz hc
  have he : U.val * A.val = H.val * U.val := by
    change (U * A).val = (H * U).val
    simp [A,←mul_assoc]
  let S := U.val.transpose * M * U.val
  have hdet : S.det ≠ 0 := by
    unfold S
    rw [det_mul,det_mul,det_transpose]
    exact mul_ne_zero (mul_ne_zero U.det_ne_zero hm) U.det_ne_zero
  have hform : A.val.transpose * S * A.val = r • S := by
    unfold S
    rw [mul_assoc A.val.transpose, mul_assoc _ U.val A.val,he,←mul_assoc A.val.transpose,←mul_assoc A.val.transpose,
      ←transpose_mul,he,transpose_mul]
    simp only [mul_assoc]
    rw [←mul_assoc H.val.transpose M,←mul_assoc (H.val.transpose * M),hM,
      smul_mul_assoc,mul_smul_comm]
  have hsq (i : Fin 4) : d i ^ 2 = r := by
    have hn : S i i ≠ 0 := by
      rw [show S = diagonal (fun j => S j j) from hS,det_diagonal] at hdet
      exact (Finset.prod_ne_zero_iff.mp hdet) i (Finset.mem_univ i)
    have hi := congrFun (congrFun hform i) i
    rw [hd,diagonal_transpose, mul_diagonal,diagonal_mul, Matrix.smul_apply] at hi
    apply mul_right_cancel₀ hn
    change d i * S i i * d i = r * S i i at hi
    rw [← hi]
    ring
  have h0 : d 0 ≠ 0 := by
    intro h
    exact hr (by rw [←hsq 0,h,zero_pow (by decide)])
  let b := fun i => decide (d i = d 0)
  have hb : diagonal d = d 0 • diagonal (fun i => if b i then 1 else -1) := by
    ext i j
    by_cases hij : i = j
    · subst j
      have hp := sq_eq_sq_iff_eq_or_eq_neg.mp ((hsq i).trans (hsq 0).symm)
      by_cases h : d i = d 0
      · simp [b,h]
      · simp [b,hp.resolve_left h]
    · simp [diagonal_apply_ne _ hij]
  refine ⟨b,d 0,h0,?_⟩
  have hh : H.val = U.val * A.val * (U⁻¹).val := by
    change H.val = (U * A * U⁻¹).val
    simp [A,←mul_assoc]
  rw [hh,hd,hb,mul_smul_comm,smul_mul_assoc]

theorem kernel [IsAlgClosed F] (Q P : Mat F) (hQ : Q.transpose = Q) (hP : P.transpose = P)
    (hd : (quadricResolventQuartic Q P).discInvariant ≠ 0) :
    ∃ U : GL (Fin 4) F, ∀ (H : GL (Fin 4) F) (r : F), r ≠ 0 →
      H.val.transpose * Q * H.val = r • Q → H.val.transpose * P * H.val = r • P →
      ∃ (b : Fin 4 → Bool) (c : F), c ≠ 0 ∧
        H.val = c • (U.val * diagonal (fun i => if b i then 1 else -1) * (U⁻¹).val) := by
  obtain ⟨t,U,z,hz,hm,hu⟩ := regular Q P hd
  let M := Q + t • P
  have hsym : M.transpose = M := by simp [M,hQ,hP]
  have hs := diagonal_form M P hsym hP hm U z hz hu
  refine ⟨U,fun H r hr h₁ h₂ => ?_⟩
  have hM : H.val.transpose * M * H.val = r • M := by
    simp only [M,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,h₁,h₂,smul_add]
    rw [smul_comm t r]
  have hc := change_commute M P hm H r hM h₂
  have hx : diagonal z * (U⁻¹).val = (U⁻¹).val * (M⁻¹ * P) := by
    have he : (U⁻¹).val * (M⁻¹ * P * U.val) * (U⁻¹).val = diagonal z * (U⁻¹).val := by
      rw [hu,←mul_assoc,←GeneralLinearGroup.coe_mul,inv_mul_cancel,GeneralLinearGroup.coe_one,one_mul]
    rw [←he,←mul_assoc, mul_assoc _ U.val,←GeneralLinearGroup.coe_mul,mul_inv_cancel,
      GeneralLinearGroup.coe_one,mul_one]
  apply diagonal_signs U H M hm r hr hM hs z hz
  simp only [GeneralLinearGroup.coe_mul, mul_assoc]
  rw [←hu,←mul_assoc H.val,←hc,mul_assoc (M⁻¹ * P),←mul_assoc (U⁻¹).val,←hx]
  simp only [mul_assoc]

end SelmerRank.QuadricPencil
