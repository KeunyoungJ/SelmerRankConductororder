import SelmerRank.HigherPencilKernel

/-! Diagonalize two regular symmetric pencils with the same determinant
quartic using one ordered set of four roots. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix
open scoped Classical MatrixGroups
namespace SelmerRank.HigherSiegel
open QuadricPencil
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]

omit [IsAlgClosed F] in
theorem pencil_matrix_root (M P : Mat F) (hm : M.det ≠ 0) (x : F)
    (hx : (quadricResolventQuartic M P).eval x 1 = 0) :
    (M⁻¹ * P).charpoly.IsRoot (-x) := by
  rw [quadricResolventQuartic_eval,quadricResolvent,one_smul] at hx
  have hzero := (mul_eq_zero.mp hx).resolve_left (by norm_num)
  rw [Polynomial.IsRoot,eval_charpoly]
  have h : M * (diagonal (fun _ => -x) - M⁻¹ * P) = -(x • M + P) := by
    rw [mul_sub,←mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm),one_mul]
    ext i j
    simp [mul_diagonal]
    ring
  change (diagonal (fun _ => -x) - M⁻¹ * P).det = 0
  exact (mul_eq_zero.mp (show M.det * (diagonal (fun _ => -x) - M⁻¹ * P).det = 0 by
    rw [←det_mul,h,det_neg,hzero,mul_zero])).resolve_left hm

omit [IsAlgClosed F] in
theorem pencil_diagonal (M P : Mat F) (hM : M.transpose = M) (hP : P.transpose = P)
    (hm : M.det ≠ 0) (z : Fin 4 → F) (hz : Function.Injective z)
    (h : ∀ i, (quadricResolventQuartic M P).eval (-z i) 1 = 0) :
    ∃ (U : GL (Fin 4) F) (d : Fin 4 → F),
      U.val.transpose * M * U.val = diagonal d ∧
      U.val.transpose * P * U.val = diagonal d * diagonal z ∧
      ∀ i, d i ≠ 0 := by
  obtain ⟨U,hU⟩ := diagonalize (M⁻¹ * P) z hz (fun i => by
    simpa only [neg_neg] using pencil_matrix_root M P hm (-z i) (h i))
  let d := fun i => (U.val.transpose * M * U.val) i i
  have hd := diagonal_form M P hM hP hm U z hz hU
  refine ⟨U,d,hd,?_,?_⟩
  · have he : P * U.val = M * U.val * diagonal z := by
      rw [mul_assoc,←hU,←mul_assoc,←mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm),one_mul]
    rw [←hd,mul_assoc,he,mul_assoc (U.val.transpose * M),mul_assoc U.val.transpose,mul_assoc M]
  · have hdet : (U.val.transpose * M * U.val).det ≠ 0 := by
      rw [det_mul,det_mul,det_transpose]
      exact mul_ne_zero (mul_ne_zero U.det_ne_zero hm) U.det_ne_zero
    rw [hd,det_diagonal] at hdet
    exact fun i => (Finset.prod_ne_zero_iff.mp hdet) i (Finset.mem_univ i)

theorem pencil_same_roots (M P N R : Mat F)
    (hm : M.det ≠ 0) (h : quadricResolventQuartic M P = quadricResolventQuartic N R)
    (hd : (quadricResolventQuartic M P).discInvariant ≠ 0) :
    N.det ≠ 0 ∧ ∃ z : Fin 4 → F, Function.Injective z ∧
      ∀ i, (quadricResolventQuartic M P).eval (-z i) 1 = 0 := by
  have he := congrArg (fun f : BinaryQuartic F => f.eval 1 0) h
  simp only [quadricResolventQuartic_eval,quadricResolvent,one_smul,zero_smul,add_zero] at he
  have hn : N.det = M.det := (mul_left_cancel₀ (by norm_num : (16:F) ≠ 0) he).symm
  have ha : (quadricResolventQuartic M P).a₀ ≠ 0 := by
    have hv := quadricResolventQuartic_eval M P 1 0
    simp [quadricResolvent,BinaryQuartic.eval] at hv
    exact hv.trans_ne (mul_ne_zero (by norm_num) hm)
  obtain ⟨x,hx,hr⟩ := roots _ hd ha
  exact ⟨hn.trans_ne hm,fun i => -x i,fun _ _ e => hx (neg_injective e),
    fun i => by rw [neg_neg]; exact hr i⟩


omit [CharZero F] [IsAlgClosed F] in
theorem pencil_det_adjust (a b : F)
    (r : Fin 4 → F) (h : (a * ∏ i, r i)^2 = b^2) :
    ∃ e : Fin 4 → F, (∀ i, (e i)^2 = (r i)^2) ∧ (a * ∏ i, e i) = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact ⟨r,fun _ => rfl,h⟩
  · let e := fun i : Fin 4 => if i = 0 then -r i else r i
    refine ⟨e,fun i => ?_,?_⟩
    · by_cases he : i = 0 <;> simp [e,he]
    · rw [Fin.prod_univ_succ] at h ⊢
      simp only [e,ite_true,Fin.succ_ne_zero,ite_false,neg_mul,mul_neg, h,neg_neg]

omit [CharZero F] in
theorem pencil_diagonal_match (U V : GL (Fin 4) F) (d e : Fin 4 → F)
    (hd : ∀ i, d i ≠ 0) (h : V.val.det^2 * (∏ i,d i) = U.val.det^2 * (∏ i,e i)) :
    ∃ r : Fin 4 → F, (∀ i, d i * (r i)^2 = e i) ∧ U.val.det * (∏ i,r i) = V.val.det := by
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (e i / d i) zero_lt_two
  have hx (i) : d i * (r i)^2 = e i := by rw [hr,mul_div_cancel₀ _ (hd i)]
  have hq : (U.val.det * (∏ i,r i))^2 = V.val.det^2 := by
    apply mul_right_cancel₀ (show (∏ i,d i) ≠ 0 from Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
    rw [mul_pow,mul_assoc,h,←Finset.prod_pow,←Finset.prod_mul_distrib]
    exact congrArg (U.val.det^2 * ·) (Finset.prod_congr rfl (fun i _ => (mul_comm _ _).trans (hx i)))
  obtain ⟨z,hz,hh⟩ := pencil_det_adjust _ _ r hq
  exact ⟨z,fun i => by rw [hz]; exact hx i,hh⟩


omit [CharZero F] [IsAlgClosed F] in
theorem pencil_change_basis (U V : GL (Fin 4) F) (r : Fin 4 → F)
    (M N : Mat F) (d e : Fin 4 → F)
    (hm : U.val.transpose * M * U.val = diagonal d)
    (hn : V.val.transpose * N * V.val = diagonal e)
    (hr : ∀ i, d i * (r i)^2 = e i) :
    let H := U.val * diagonal r * (V⁻¹).val
    H.transpose * M * H = N := by
  let B := U.val * diagonal r
  have he : B.transpose * M * B = V.val.transpose * N * V.val := by
    rw [hn]
    unfold B
    rw [transpose_mul,diagonal_transpose,mul_assoc (diagonal r),mul_assoc (diagonal r),
      ←mul_assoc (U.val.transpose * M),hm,diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    rw [←hr]
    ring
  change (B * (V⁻¹).val).transpose * M * (B * (V⁻¹).val) = _
  rw [transpose_mul,mul_assoc (V⁻¹).val.transpose,mul_assoc (V⁻¹).val.transpose,
    ←mul_assoc (B.transpose * M),he,←mul_assoc (V⁻¹).val.transpose,
    ←mul_assoc (V⁻¹).val.transpose,←mul_assoc (V⁻¹).val.transpose,←transpose_mul,
    show V.val * (V⁻¹).val = 1 from V.val_inv,transpose_one,one_mul,mul_assoc]
  exact (congrArg (N * ·) (show V.val * (V⁻¹).val = 1 from V.val_inv)).trans (mul_one _)


theorem pencil_congruent (M P N R : Mat F)
    (hm : M.det ≠ 0) (hM : M.transpose = M) (hP : P.transpose = P)
    (hN : N.transpose = N) (hR : R.transpose = R)
    (h : quadricResolventQuartic M P = quadricResolventQuartic N R)
    (hd : (quadricResolventQuartic M P).discInvariant ≠ 0) :
    ∃ H : Mat F, H.det = 1 ∧ H.transpose * M * H = N ∧ H.transpose * P * H = R := by
  obtain ⟨hn,z,hz,hr⟩ := pencil_same_roots M P N R hm h hd
  obtain ⟨U,d,hu,hu',hdu⟩ := pencil_diagonal M P hM hP hm z hz hr
  obtain ⟨V,e,hv,hv',_⟩ := pencil_diagonal N R hN hR hn z hz (by rw [←h]; exact hr)
  have he : M.det = N.det := by
    have hh := congrArg (fun f : BinaryQuartic F => f.eval 1 0) h
    simp only [quadricResolventQuartic_eval,quadricResolvent,one_smul,zero_smul,add_zero] at hh
    exact mul_left_cancel₀ (by norm_num : (16:F) ≠ 0) hh
  have hq : V.val.det^2 * (∏ i,d i) = U.val.det^2 * (∏ i,e i) := by
    rw [←det_diagonal,←det_diagonal,←hu,←hv]
    simp only [det_mul,det_transpose,he]
    ring
  obtain ⟨r,hr',hdet⟩ := pencil_diagonal_match U V d e hdu hq
  refine ⟨U.val * diagonal r * (V⁻¹).val,?_,pencil_change_basis U V r M N d e hu hv hr',?_⟩
  · rw [det_mul,det_mul,det_diagonal,hdet,←det_mul]
    exact (congrArg Matrix.det (show V.val * (V⁻¹).val = 1 from V.val_inv)).trans det_one
  · rw [diagonal_mul_diagonal] at hu' hv'
    refine pencil_change_basis U V r P R _ _ hu' hv' (fun i => ?_)
    rw [←hr']
    ring


theorem pencil_same (Q P R S : Mat F)
    (hQ : Q.transpose = Q) (hP : P.transpose = P)
    (hR : R.transpose = R) (hS : S.transpose = S)
    (h : quadricResolventQuartic Q P = quadricResolventQuartic R S)
    (hd : (quadricResolventQuartic Q P).discInvariant ≠ 0) :
    ∃ H : Mat F, H.det = 1 ∧ H.transpose * Q * H = R ∧ H.transpose * P * H = S := by
  obtain ⟨t,ht⟩ := invertible_combination Q P hd
  let g : Matrix (Fin 2) (Fin 2) F := !![1,t;0,1]
  have hg : g.det = 1 := by simp [g,det_fin_two]
  have he (A B : Mat F) : quadricResolventQuartic (A+t • B) B =
      (quadricResolventQuartic A B).transform g.transpose := by
    have he := quadricPairTransform_resolvent A B g 1 (by simp [hg])
    rw [show quadricPairTransform A B g 1 = (A+t • B,B) from by simp [quadricPairTransform,g]] at he
    exact he
  have hn : (quadricResolventQuartic (Q+t • P) P).discInvariant ≠ 0 := by
    rw [he]
    exact ((quadricResolventQuartic Q P).normalized_transform g.transpose
      (by rw [det_transpose,hg]; exact one_ne_zero)).2.2.mpr hd
  obtain ⟨H,hH,hM,hN⟩ := pencil_congruent (Q+t • P) P (R+t • S) S ht
    (by rw [transpose_add,transpose_smul,hQ,hP]) hP
    (by rw [transpose_add,transpose_smul,hR,hS]) hS (by rw [he,he,h]) hn
  rw [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,hN] at hM
  exact ⟨H,hH,add_right_cancel hM,hN⟩


open HigherRecord HigherWeilNormalized

theorem pencil_same_vector (x y : Fin 20 → F) (hd : quadricDiscriminant x ≠ 0)
    (h : HigherRecord.resolvent x = HigherRecord.resolvent y) :
    ∃ H : Mat F, H.det = 1 ∧ quadricVectorTransform x 1 H = y := by
  obtain ⟨H,hH,h₁,h₂⟩ := pencil_same _ _ _ _ (quadricCoordinates_symmetric x).1
    (quadricCoordinates_symmetric x).2 (quadricCoordinates_symmetric y).1
    (quadricCoordinates_symmetric y).2 h hd
  refine ⟨H,hH,?_⟩
  rw [←quadricTensorCoefficients_tensor y,quadricVectorTransform]
  apply congrArg quadricTensorCoefficients
  funext i
  fin_cases i <;> simp [matrixSpanTransform,quadricTensor,Fin.sum_univ_two,h₁,h₂,Matrix.one_apply]

omit [IsAlgClosed F] in
theorem pencil_normalized (x : Fin 20 → F) (hd : quadricDiscriminant x ≠ 0) :
    let f := (HigherRecord.resolvent x).scaleCoeffs (16:F)⁻¹
    f.nonsingular ∧ f.normalizedA = invFour x 0 ∧ f.normalizedB = invFour x 1 := by
  let g := HigherRecord.resolvent x
  have h := BinaryQuartic.scaleCoeffs_IJ g (16:F)⁻¹
  have he := quadricInvariantPair_eval x
  change quadricDeltaStarInvariantPair.evalA x = -27*g.I ∧
    quadricDeltaStarInvariantPair.evalB x = -27*g.J at he
  refine ⟨?_,?_,?_⟩
  · change 4*(g.scaleCoeffs (16:F)⁻¹).I^3 - (g.scaleCoeffs (16:F)⁻¹).J^2 ≠ 0
    rw [h.1,h.2, show 4*((16:F)⁻¹^2*g.I)^3 - ((16:F)⁻¹^3*g.J)^2 =
      ((16:F)⁻¹)^6 * (4*g.I^3 - g.J^2) by ring]
    exact mul_ne_zero (by norm_num) hd
  · change -(g.scaleCoeffs (16:F)⁻¹).I/48 = quadricDeltaStarInvariantPair.evalA x / 331776
    rw [h.1,he.1]
    ring
  · change -(g.scaleCoeffs (16:F)⁻¹).J/1728 = quadricDeltaStarInvariantPair.evalB x / 191102976
    rw [h.2,he.2]
    ring


theorem pencil_geometric (x : Fin 20 → F) (hd : quadricDiscriminant x ≠ 0) :
    ∃ g : QuadricWeilGroup.GroupFour F, (WeilPairAction.four F).act g (sectionFour (invFour x)) = x := by
  let f := (HigherRecord.resolvent x).scaleCoeffs (16:F)⁻¹
  obtain ⟨hn,hA,hB⟩ := pencil_normalized x hd
  obtain ⟨G,hG⟩ := f.exists_geometric_normalization hn
  let M := diagonal ![G.val.det⁻¹,1,1,1]
  have hM : G.val.det * M.det = 1 := by
    simp only [M,det_diagonal,Fin.prod_univ_succ,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Fin.prod_univ_zero,mul_one]
    exact mul_inv_cancel₀ G.det_ne_zero
  let y := quadricVectorTransform x G.val M
  have hy : HigherRecord.resolvent y = HigherRecord.resolvent (sectionFour (invFour x)) := by
    rw [show y = _ from rfl,pencil_change _ _ _ hM,pencil_section]
    rw [show HigherRecord.resolvent x = f.scaleCoeffs 16 by
      rw [show f = _ from rfl,BinaryQuartic.scaleCoeffs_mul,mul_inv_cancel₀ (by norm_num : (16:F) ≠ 0),
        BinaryQuartic.scaleCoeffs_one],BinaryQuartic.scaleCoeffs_transform,hG,hA,hB]
  have hdy : quadricDiscriminant y ≠ 0 := by
    rw [show y = _ from rfl,quadricVectorTransform_relative_discriminant _ _ _ G.det_ne_zero,
      hM,one_pow,one_mul]
    exact hd
  obtain ⟨H,hH,he⟩ := pencil_same_vector _ _ hdy hy
  let C := WeilPairAction.four F
  obtain ⟨a,ha,hq⟩ := C.lift G.val (M * H) (by rw [pow_one,det_mul,hH,mul_one,hM])
  have hf : C.act (C.project a)⁻¹ x = sectionFour (invFour x) := by
    rw [C.act_project,ha,hq]
    change quadricVectorTransform x G.val (M*H) = _
    rw [←mul_one G.val,←quadricVectorTransform_mul]
    exact he
  exact ⟨C.project a,by rw [←hf,←C.act_mul,mul_inv_cancel,C.act_one]⟩


theorem pencil_geometric_over {E : Type} [Field E] [CharZero E]
    (φ : E →+* F) (x : Fin 20 → E) (hd : quadricDiscriminant x ≠ 0) :
    ∃ (g : QuadricWeilGroup.GroupFour F) (z : Fin 2 → F),
      (WeilPairAction.four F).act g (sectionFour z) = φ ∘ x := by
  have h : quadricDiscriminant (φ ∘ x) ≠ 0 := by
    change quadricDiscriminant (fun i => φ (x i)) ≠ 0
    rw [←quadricDiscriminant_map]
    exact (map_ne_zero φ).mpr hd
  obtain ⟨g,hg⟩ := pencil_geometric (φ ∘ x) h
  exact ⟨g,_,hg⟩

end SelmerRank.HigherSiegel
