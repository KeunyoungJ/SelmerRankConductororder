import SelmerRank.HigherPfaffianFactor

/-! Transvections fix each factor of the quintic-model discriminant
on the nonsingular locus. A determinant-one diagonal is a product
of transvections. -/
set_option autoImplicit false
set_option maxRecDepth 1800
set_option maxHeartbeats 1100000
noncomputable section
open Matrix Polynomial
open scoped Classical
namespace SelmerRank.HigherSiegel

theorem det_one_discr (hInv : FisherPfaffianRelativeInvariantInput)
    {T : Type} [CommRing T] [IsDomain T] [CharZero T] (φ : ℚ →+* T)
    (x : Fin 50 → ℚ) (G H : Matrix (Fin 5) (Fin 5) T) (hg : G.det = 1) (hh : H.det = 1) :
    pfaffianDiscriminant (pfaffianActionMatrix G H *ᵥ (fun i => φ (x i))) =
      φ (pfaffianDiscriminant x) := by
  have hr := pfaffianActionMatrix_charZero_relative hInv (fun i => φ (x i)) G H
    (hg.trans_ne one_ne_zero) (hh.trans_ne one_ne_zero)
  rw [hg,hh,one_pow,one_mul,one_pow,one_mul] at hr
  exact hr.trans (pfaffianDiscriminant_map x φ).symm

theorem det_one_eval (x : Fin 50 → ℚ) (G H : Matrix (Fin 5) (Fin 5) ℚ[X]) (u : ℚ) :
    (fun a => (pfaffianActionMatrix G H *ᵥ (fun i => C (x i)) : Fin 50 → ℚ[X]) a |>.eval u) =
      pfaffianVectorTransform x (G.map (evalRingHom u)) (H.map (evalRingHom u)) := by
  change (fun a => evalRingHom u ((pfaffianActionMatrix G H *ᵥ _) a)) = _
  rw [pfaffianActionVector_map,pfaffianActionMatrix_field]
  simp only [coe_evalRingHom,eval_C]

theorem det_one_path (hInv : FisherPfaffianRelativeInvariantInput)
    {p q : FactorPoly} (h : p*q = MvPolynomial.map (Int.castRingHom ℚ) pfaffianDiscriminantPolynomial)
    (x : Fin 50 → ℚ) (hx : pfaffianDiscriminant x ≠ 0)
    (G H : Matrix (Fin 5) (Fin 5) ℚ[X]) (hg : G.det = 1) (hh : H.det = 1)
    (s t : ℚ) :
    pathEval p (pfaffianVectorTransform x (G.map (evalRingHom s)) (H.map (evalRingHom s))) =
      pathEval p (pfaffianVectorTransform x (G.map (evalRingHom t)) (H.map (evalRingHom t))) := by
  let y := pfaffianActionMatrix G H *ᵥ (fun i => C (x i))
  have he : pfaffianDiscriminant y = C (pfaffianDiscriminant x) * X^0 :=
    by rw [pow_zero,mul_one]; exact det_one_discr hInv C x G H hg hh
  obtain ⟨hkl,hf⟩ := path_factor h y hx he
  have hk : (pathEval p y).natDegree = 0 := by omega
  rw [hk] at hf
  simp only [pow_zero,mul_one] at hf
  rw [←det_one_eval,←det_one_eval]
  exact (hf s).trans (hf t).symm

theorem factor_transvection (hInv : FisherPfaffianRelativeInvariantInput)
    {p q : FactorPoly} (h : p*q = MvPolynomial.map (Int.castRingHom ℚ) pfaffianDiscriminantPolynomial)
    (x : Fin 50 → ℚ) (hx : pfaffianDiscriminant x ≠ 0)
    (i j : Fin 5) (hij : i ≠ j) (b : Bool) (t : ℚ) :
    let M := Matrix.transvection i j t
    pathEval p (pfaffianVectorTransform x (if b then M else 1) (if b then 1 else M)) =
      pathEval p x := by
  let M : Matrix (Fin 5) (Fin 5) ℚ[X] := Matrix.transvection i j X
  let G := if b then M else 1
  let H := if b then 1 else M
  have hd : M.det = 1 := det_transvection_of_ne i j hij _
  have hg : G.det = 1 := by cases b <;> simp [G,hd]
  have hh : H.det = 1 := by cases b <;> simp [H,hd]
  have hm (s : ℚ) : M.map (evalRingHom s) = transvection i j s := by
    ext u v
    simp [M,Matrix.transvection,Matrix.one_apply,Matrix.single_apply]
    split <;> split <;> simp
  have ho (s : ℚ) : (1:Matrix (Fin 5) (Fin 5) ℚ[X]).map (evalRingHom s) = 1 := by
    ext u v
    simp [Matrix.one_apply]
    split <;> simp
  have he := det_one_path hInv h x hx G H hg hh t 0
  cases b <;> simp only [G,H,Bool.false_eq_true,ite_true,ite_false,hm,ho,transvection_zero,
    pfaffianVectorTransform_one] at he ⊢ <;> exact he

theorem factor_diagonal (i j : Fin 5) (hij : i ≠ j) (a : ℚ) (ha : a ≠ 0) :
    (SpecialLinearGroup.diag2n hij a ha).val =
      transvection i j (a-1) * transvection j i 1 *
        transvection i j (a⁻¹-1) * transvection j i (-a) := by
  ext u v
  rw [SpecialLinearGroup.diag2n_coe]
  by_cases hv : v = i
  · subst v
    simp only [mul_transvection_apply_same,mul_transvection_apply_of_ne _ _ _ _ hij,
      mul_transvection_apply_of_ne _ _ _ _ hij.symm]
    by_cases hu : u = i
    · subst u
      simp [transvection,one_apply,hij,hij.symm]
      field_simp
      simp
    by_cases hu' : u = j
    · subst u
      simp [transvection,one_apply,hij,hij.symm]
      field_simp
      ring
    simp [transvection,one_apply,hu,hu',Ne.symm hu]
  by_cases hv' : v = j
  · subst v
    rw [mul_transvection_apply_of_ne _ _ _ _ hij.symm,mul_transvection_apply_same,
      mul_transvection_apply_of_ne _ _ _ _ hij.symm,mul_transvection_apply_same]
    by_cases hu : u = i
    · subst u
      simp [transvection,one_apply,hij,hij.symm]
      field_simp
      ring
    by_cases hu' : u = j
    · subst u
      simp [transvection,one_apply,hij,hij.symm]
    simp [transvection,one_apply,hu,hu',Ne.symm hu]
  rw [mul_transvection_apply_of_ne _ _ _ _ hv,mul_transvection_apply_of_ne _ _ _ _ hv',
    mul_transvection_apply_of_ne _ _ _ _ hv]
  by_cases he : u = v
  · subst u
    simp [transvection,one_apply,hv,hv',Ne.symm hv']
  simp [transvection,one_apply,he,Ne.symm hv']


theorem factor_special_linear (hInv : FisherPfaffianRelativeInvariantInput)
    {p q : FactorPoly} (h : p*q = MvPolynomial.map (Int.castRingHom ℚ) pfaffianDiscriminantPolynomial)
    (x : Fin 50 → ℚ) (hx : pfaffianDiscriminant x ≠ 0)
    (G : SpecialLinearGroup (Fin 5) ℚ) (b : Bool) :
    pathEval p (pfaffianVectorTransform x (if b then G.val else 1) (if b then 1 else G.val)) =
      pathEval p x := by
  let P (A : Matrix (Fin 5) (Fin 5) ℚ) := A.det = 1 ∧ ∀ y : Fin 50 → ℚ, pfaffianDiscriminant y ≠ 0 →
    pathEval p (pfaffianVectorTransform y (if b then A else 1) (if b then 1 else A)) = pathEval p y
  have ht (i j : Fin 5) (hij : i ≠ j) (t : ℚ) : P (transvection i j t) :=
    ⟨det_transvection_of_ne i j hij t,fun y hy => factor_transvection hInv h y hy i j hij b t⟩
  have hp (A B : Matrix (Fin 5) (Fin 5) ℚ) (ha : P A) (hb : P B) : P (A*B) := by
    refine ⟨by rw [det_mul,ha.1,hb.1,mul_one],fun y hy => ?_⟩
    have hA : (if b then A else 1).det = 1 := by cases b <;> simp [ha.1]
    have hB : (if b then 1 else A).det = 1 := by cases b <;> simp [ha.1]
    have he : pfaffianDiscriminant (pfaffianVectorTransform y (if b then A else 1) (if b then 1 else A)) ≠ 0 := by
      rw [hInv ℚ _ _ _ (hA.trans_ne one_ne_zero) (hB.trans_ne one_ne_zero),hA,hB,one_pow,mul_one,one_pow,one_mul]
      exact hy
    have hc := (hb.2 _ he).trans (ha.2 _ hy)
    rw [pfaffianVectorTransform_mul] at hc
    cases b <;> simpa using hc
  have hg : P G.val := by
    refine SpecialLinearGroup.diagonal_transvection_induction' (fun g => P g.val) G ?_ ?_ ?_
    · intro i j hij a ha
      rw [factor_diagonal i j hij a ha]
      exact hp _ _ (hp _ _ (hp _ _ (ht i j hij _) (ht j i hij.symm _)) (ht i j hij _)) (ht j i hij.symm _)
    · exact fun i j hij t => ht i j hij t
    · exact fun A B => hp A.val B.val
  exact hg.2 x hx

theorem factor_both_sl (hInv : FisherPfaffianRelativeInvariantInput)
    {p q : FactorPoly} (h : p*q = MvPolynomial.map (Int.castRingHom ℚ) pfaffianDiscriminantPolynomial)
    (x : Fin 50 → ℚ) (hx : pfaffianDiscriminant x ≠ 0)
    (G H : Matrix (Fin 5) (Fin 5) ℚ) (hg : G.det = 1) (hh : H.det = 1) :
    pathEval p (pfaffianVectorTransform x G H) = pathEval p x := by
  have hx' : pfaffianDiscriminant (pfaffianVectorTransform x G 1) ≠ 0 := by
    rw [hInv ℚ _ _ _ (hg.trans_ne one_ne_zero) (by simp),hg,det_one,one_pow,mul_one,one_pow,one_mul]
    exact hx
  have ha := factor_special_linear hInv h x hx ⟨G,hg⟩ true
  have hb := factor_special_linear hInv h _ hx' ⟨H,hh⟩ false
  change pathEval p (pfaffianVectorTransform x G 1) = _ at ha
  change pathEval p (pfaffianVectorTransform (pfaffianVectorTransform x G 1) 1 H) = _ at hb
  rw [pfaffianVectorTransform_mul,mul_one,one_mul] at hb
  exact hb.trans ha

end SelmerRank.HigherSiegel
