import SelmerRank.RepresentationTorusStability
import SelmerRank.QuadricRepeatedFactor
import SelmerRank.SelectedRecordPrecision

/-! A rational diagonal stabilizer of a regular pair of quadrics.
The first factor acts on the binary resolvent. A nontrivial absolute
value in the second factor forces a common zero corner or a repeated
linear factor of the resolvent. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.QuadricTorus
abbrev Mat := Matrix (Fin 4) (Fin 4) ℚ

theorem scale (f : BinaryQuartic ℚ) (a b : ℚ) (hab : a*b = 1)
    (h : f.transform (diagonal ![a,b]) = f) (hd : f.discInvariant ≠ 0) : a^2 = 1 := by
  have h0 := congrArg BinaryQuartic.a₀ h
  have h1 := congrArg BinaryQuartic.a₁ h
  have h3 := congrArg BinaryQuartic.a₃ h
  have h4 := congrArg BinaryQuartic.a₄ h
  simp [BinaryQuartic.transform, BinaryQuartic.substitute, BinaryQuartic.scaleCoeffs,
    det_diagonal,Fin.prod_univ_two,hab] at h0 h1 h3 h4
  by_contra hn
  have ha' : a^4 ≠ 1 := by
    intro he
    have hq : (a^2-1)*(a^2+1) = 0 := by linear_combination he
    exact hn (sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_right (by positivity)))
  have hb' : b^2 ≠ 1 := by
    intro he
    apply hn
    calc
      a^2 = (a*b)^2 := by rw [mul_pow,he,mul_one]
      _ = 1 := by rw [hab,one_pow]
  have hb'' : b^4 ≠ 1 := by
    intro he
    apply ha'
    calc
      a^4 = (a*b)^4 := by rw [mul_pow,he,mul_one]
      _ = 1 := by rw [hab,one_pow]
  have h00 : f.a₀ = 0 := (mul_eq_zero.mp (show f.a₀*(a^4-1)=0 by linear_combination h0)).resolve_right
    (sub_ne_zero.mpr ha')
  have h11 : f.a₁ = 0 := (mul_eq_zero.mp (show f.a₁*(a^2-1)=0 by
    linear_combination h1 - f.a₁ * a^2 * hab)).resolve_right (sub_ne_zero.mpr hn)
  have h33 : f.a₃ = 0 := (mul_eq_zero.mp (show f.a₃*(b^2-1)=0 by
    linear_combination h3 - f.a₃ * b^2 * hab)).resolve_right (sub_ne_zero.mpr hb')
  have h44 : f.a₄ = 0 := (mul_eq_zero.mp (show f.a₄*(b^4-1)=0 by linear_combination h4)).resolve_right
    (sub_ne_zero.mpr hb'')
  apply hd
  rw [BinaryQuartic.discInvariant,BinaryQuartic.I,BinaryQuartic.J,h00,h11,h33,h44]
  ring

theorem perm (Q P : Mat) (σ : Equiv.Perm (Fin 4)) :
    quadricResolventQuartic (Q.submatrix σ σ) (P.submatrix σ σ) =
      quadricResolventQuartic Q P := by
  apply BinaryQuartic.eq_of_eval_eq
  intro x y
  rw [quadricResolventQuartic_eval,quadricResolventQuartic_eval,quadricResolvent,quadricResolvent]
  change 16 * ((x • Q + y • P).submatrix σ σ).det = _
  rw [det_submatrix_equiv_self]

theorem two_indices {i j : Fin 4} (h : i ≠ j) : ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
  let τ := Equiv.swap 0 i
  have h₀ : τ 0 = i := Equiv.swap_apply_left _ _
  have h₁ : τ.symm j ≠ 0 := by
    intro he
    exact h (h₀.symm.trans (τ.symm_apply_eq.mp he).symm)
  refine ⟨τ * Equiv.swap 1 (τ.symm j),?_,?_⟩
  · rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne (by decide) h₁.symm,h₀]
  · rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.apply_symm_apply]

theorem row (Q P : Mat) (hQ : Q.transpose = Q) (hP : P.transpose = P)
    (hd : (quadricResolventQuartic Q P).discInvariant ≠ 0) (i : Fin 4) (hdiag : Q i i = 0 ∧ P i i = 0) :
    ∃ j k, j ≠ k ∧ (Q i j ≠ 0 ∨ P i j ≠ 0) ∧ (Q i k ≠ 0 ∨ P i k ≠ 0) := by
  by_contra! h
  have he : ∃ j, ∀ k, k ≠ j → Q i k = 0 ∧ P i k = 0 := by
    by_cases hr : ∃ j, Q i j ≠ 0 ∨ P i j ≠ 0
    · obtain ⟨j,hj⟩ := hr
      exact ⟨j,fun k hk => by simpa using h j k hk.symm hj⟩
    · push Not at hr
      exact ⟨0,fun k _ => hr k⟩
  obtain ⟨j,hj⟩ := he
  have hij : i ≠ j := by
    intro he
    subst j
    have h0 (k : Fin 4) : Q i k = 0 ∧ P i k = 0 := by
      by_cases h : k = i
      · rw [h]
        exact hdiag
      exact hj k h
    let σ := Equiv.swap 0 i
    have hσ : σ 0 = i := Equiv.swap_apply_left _ _
    apply hd
    rw [← perm Q P σ]
    exact quadricForbidden_firstRowPair _ _ (fun k _ => by rw [submatrix_apply,hσ]; exact (h0 _).1)
      (fun k _ => by rw [submatrix_apply,hσ]; exact (h0 _).2)
      (congrArg (fun M : Mat => M.submatrix σ σ) hQ) (congrArg (fun M : Mat => M.submatrix σ σ) hP)
  obtain ⟨τ,h0,h1⟩ := two_indices hij
  let σ := τ * Equiv.swap 1 3
  have h0' : σ 0 = i := by rw [show σ 0 = τ 0 from rfl,h0]
  have h3' : σ 3 = j := by simp [σ,h1]
  have ht (k : Fin 4) (hk : k.val < 3) : Q (σ 0) (σ k) = 0 ∧ P (σ 0) (σ k) = 0 := by
    rw [h0']
    exact hj _ (fun h => by have := σ.injective (h.trans h3'.symm); subst k; simp at hk)
  apply hd
  rw [← perm Q P σ]
  exact quadricForbidden_firstRowPair _ _ (fun k hk => (ht k hk).1) (fun k hk => (ht k hk).2)
    (congrArg (fun M : Mat => M.submatrix σ σ) hQ) (congrArg (fun M : Mat => M.submatrix σ σ) hP)

theorem corner (Q P : Mat) (hQ : Q.transpose = Q) (hP : P.transpose = P)
    (hd : (quadricResolventQuartic Q P).discInvariant ≠ 0) {i j : Fin 4} (h : i ≠ j)
    (hz : ∀ a b, (a = i ∨ a = j) → (b = i ∨ b = j) → Q a b = 0 ∧ P a b = 0) :
    False := by
  obtain ⟨σ,h0,h1⟩ := two_indices h
  have hs (k : Fin 4) (hk : k.val < 2) : σ k = i ∨ σ k = j := by
    fin_cases k <;> simp [h0,h1] at *
  apply hd
  rw [←perm Q P σ]
  exact quadricForbidden_corner _ _ (fun a b ha hb => (hz _ _ (hs a ha) (hs b hb)).1)
    (fun a b ha hb => (hz _ _ (hs a ha) (hs b hb)).2)
    (congrArg (fun M : Mat => M.submatrix σ σ) hQ) (congrArg (fun M : Mat => M.submatrix σ σ) hP)

theorem second (Q P : Mat) (hQ : Q.transpose = Q) (hP : P.transpose = P)
    (hd : (quadricResolventQuartic Q P).discInvariant ≠ 0)
    (t : Fin 4 → ℚ) (h : ∀ i j, (t i * t j)^2 ≠ 1 → Q i j = 0 ∧ P i j = 0) :
    ∀ i, (t i)^2 = 1 := by
  intro i
  by_contra hi
  have he : (t i * t i)^2 ≠ 1 := by
    intro e
    exact hi (sub_eq_zero.mp ((mul_eq_zero.mp
      (show ((t i)^2-1)*((t i)^2+1) = 0 by linear_combination e)).resolve_right (by positivity)))
  obtain ⟨j,k,hjk,hj,hk⟩ := row Q P hQ hP hd i (h i i he)
  have hc (l : Fin 4) (hl : Q i l ≠ 0 ∨ P i l ≠ 0) : (t i)^2 * (t l)^2 = 1 := by
    rw [← mul_pow]
    by_contra hn
    exact hl.elim (fun hx => hx (h i l hn).1) (fun hx => hx (h i l hn).2)
  have hj' := hc j hj
  have hk' := hc k hk
  have ht : (t j)^2 = (t k)^2 :=
    mul_left_cancel₀ (left_ne_zero_of_mul (hj'.trans_ne one_ne_zero)) (hj'.trans hk'.symm)
  have hn : (t j)^2 ≠ 1 := fun e => hi (by rw [e,mul_one] at hj'; exact hj')
  have hs (z : Fin 4) (hz : z = j ∨ z = k) : (t z)^2 = (t j)^2 := by
    rcases hz with rfl | rfl
    · rfl
    · exact ht.symm
  apply corner Q P hQ hP hd hjk
  intro a b ha hb
  apply h a b
  rw [mul_pow,hs a ha,hs b hb]
  intro e
  exact hn (sub_eq_zero.mp ((mul_eq_zero.mp
    (show ((t j)^2-1)*((t j)^2+1) = 0 by linear_combination e)).resolve_right (by positivity)))

theorem coords (p : (Fin 2 → ℚ) × (Fin 4 → ℚ)) (a : Fin 20 → ℚ)
    (h : quadricDiagonalCoordinates p a = a) :
    (∀ i j, p.1 0 * p.2 i * p.2 j * (quadricCoordinates a).1 i j = (quadricCoordinates a).1 i j) ∧
    (∀ i j, p.1 1 * p.2 i * p.2 j * (quadricCoordinates a).2 i j = (quadricCoordinates a).2 i j) := by
  let k : Fin 4 → Fin 4 → Fin 20 := ![![0,1,2,3],![1,4,5,6],![2,5,7,8],![3,6,8,9]]
  have hp (i j : Fin 4) : (p.2 (quadricTorusIndex (k i j)).2.1) *
      (p.2 (quadricTorusIndex (k i j)).2.2) = p.2 i * p.2 j := by
    have he : (quadricTorusIndex (k i j)).2 = (i,j) ∨ (quadricTorusIndex (k i j)).2 = (j,i) := by
      fin_cases i <;> fin_cases j <;> decide
    rcases he with he|he
    · rw [he]
    · rw [he,mul_comm]
  have hq (i j : Fin 4) : (p.2 (quadricTorusIndex (k i j + 10)).2.1) *
      (p.2 (quadricTorusIndex (k i j + 10)).2.2) = p.2 i * p.2 j := by
    have he : (quadricTorusIndex (k i j + 10)).2 = (i,j) ∨ (quadricTorusIndex (k i j + 10)).2 = (j,i) := by
      fin_cases i <;> fin_cases j <;> decide
    rcases he with he|he
    · rw [he]
    · rw [he,mul_comm]
  constructor
  · intro i j
    have he := congrFun h (k i j)
    rw [quadricDiagonalCoordinates,mul_assoc (p.1 _),hp] at he
    rw [mul_assoc (p.1 0)]
    have h0 : (quadricTorusIndex (k i j)).1 = 0 := by fin_cases i <;> fin_cases j <;> decide
    rw [h0] at he
    have ha : (quadricCoordinates a).1 i j = a (k i j) := by fin_cases i <;> fin_cases j <;> rfl
    rw [ha]
    exact he
  · intro i j
    have he := congrFun h (k i j + 10)
    rw [quadricDiagonalCoordinates,mul_assoc (p.1 _),hq] at he
    rw [mul_assoc (p.1 1)]
    have h1 : (quadricTorusIndex (k i j + 10)).1 = 1 := by fin_cases i <;> fin_cases j <;> decide
    rw [h1] at he
    have ha : (quadricCoordinates a).2 i j = a (k i j + 10) := by fin_cases i <;> fin_cases j <;> rfl
    rw [ha]
    exact he

theorem stabilizer (a : Fin 20 → ℚ) (hd : quadricDiscriminant a ≠ 0)
    (p : (Fin 2 → ℚ) × (Fin 4 → ℚ)) (h1 : ∏ i, p.1 i = 1) (h2 : ∏ i, p.2 i = 1)
    (h : quadricDiagonalCoordinates p a = a) :
    (∀ i, (p.1 i)^2 = 1) ∧ (∀ j, (p.2 j)^2 = 1) := by
  let Q := (quadricCoordinates a).1
  let P := (quadricCoordinates a).2
  obtain ⟨hq,hp⟩ := coords p a h
  let g := diagonal p.1
  let t := diagonal p.2
  have he : quadricPairTransform Q P g t = (Q,P) := by
    apply Prod.ext <;> ext i j <;>
      simp [quadricPairTransform,g,t,diagonal_mul,mul_diagonal,Matrix.diagonal_transpose]
    · refine Eq.trans ?_ (hq i j)
      change p.1 0 * (p.2 i * Q i j * p.2 j) = p.1 0 * p.2 i * p.2 j * Q i j
      ring
    · refine Eq.trans ?_ (hp i j)
      change p.1 1 * (p.2 i * P i j * p.2 j) = p.1 1 * p.2 i * p.2 j * P i j
      ring
  have ht := quadricPairTransform_resolvent Q P g t (by simp [g,t,det_diagonal,h1,h2])
  rw [he,show g.transpose = diagonal ![p.1 0,p.1 1] by
    rw [show g = diagonal p.1 from rfl,diagonal_transpose]
    congr 1
    ext i
    fin_cases i <;> rfl] at ht
  have h01 : p.1 0 * p.1 1 = 1 := by simpa [Fin.prod_univ_two] using h1
  have h0 := scale _ _ _ h01 ht.symm hd
  have ha : ∀ i, (p.1 i)^2 = 1 := by
    intro i
    fin_cases i
    · exact h0
    · have he' := congrArg (fun a : ℚ => a^2) h01
      rw [mul_pow,h0,one_mul,one_pow] at he'
      exact he'
  refine ⟨ha, second Q P ?_ ?_ hd p.2 ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j hz
    have hx (l : Fin 2) (v : ℚ) (hv : p.1 l * p.2 i * p.2 j * v = v) : v = 0 := by
      by_contra hn
      have he' := mul_right_cancel₀ hn (hv.trans (one_mul v).symm)
      apply hz
      have hg := congrArg (fun a : ℚ => a^2) he'
      rw [mul_pow,mul_pow,ha,one_mul,one_pow] at hg
      rw [mul_pow]
      exact hg
    exact ⟨hx 0 _ (hq i j),hx 1 _ (hp i j)⟩

theorem finite : QuadricFiniteDiagonalStabilizerInput := by
  intro a hd
  let S : Set ℚ := {1,-1}
  have hs : S.Finite := (Set.finite_singleton _).insert _
  have hem (b : ℚ) (h : b ^ 2 = 1) : b ∈ S := by
    have h' := sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow _).symm)
    simpa [S] using h'
  let : Finite S := hs.to_subtype
  let f (p : (Fin 2 → S) × (Fin 4 → S)) := ((fun i => (p.1 i).val),fun j => (p.2 j).val)
  refine (Set.finite_range f).subset ?_
  rintro p ⟨h₁,h₂,h⟩
  obtain ⟨h₁',h₂'⟩ := stabilizer a hd p h₁ h₂ h
  exact ⟨(fun i => ⟨p.1 i,hem _ (h₁' i)⟩,fun j => ⟨p.2 j,hem _ (h₂' j)⟩),rfl⟩

open NumberField
open scoped NumberField
variable {K : Type} [Field K] [NumberField K]

theorem quadricBadCosetProduct_bound_actual :
    ∃ C : ℕ,0<C ∧ ∀ x : Fin 20→𝓞 K,quadricDeltaStarData.eval x≠0→
      Finite (∀ v : idealPrimeSupport (quadricDeltaStarData.badIdeal x),
        admissibleQuadricCosets v.val (fun i=>algebraMap (𝓞 K) (LocalIntegers v.val) (x i))) ∧
      (Nat.card (∀ v : idealPrimeSupport (quadricDeltaStarData.badIdeal x),
        admissibleQuadricCosets v.val (fun i=>algebraMap (𝓞 K) (LocalIntegers v.val) (x i))):ℝ)≤
        ((quadricDeltaStarData.badIdeal x).val.absNorm:ℝ)^C :=
  quadricBadCosetProduct_bound finite

theorem quadric_selectedRecord_cosets_actual :
    ∃ c : ℕ,0<c ∧∀ (S T : Finset (FinitePrime K)) (x y : HomogeneousDiscriminant.AdelicVectors K 20)
      (v : FinitePrime K),
      v∈S∪idealPrimeSupport (quadricDeltaStarData.selectedIdeal S x T) →
      quadricDeltaStarData.eval (x v)≠0 →
      localVectorCongruent v (x v) (y v)
        (recordPrecisionOrder S (quadricDeltaStarData.selectedIdeal S x T) c v) →
      admissibleQuadricCosets v (x v)=admissibleQuadricCosets v (y v) ∧
      smoothAdmissibleQuadricCosets v (x v)=smoothAdmissibleQuadricCosets v (y v) :=
  quadric_selectedRecord_cosets finite

theorem smoothAdmissibleQuadricCosets_card_actual :
    ∃ C N : ℕ,∀ (w : FinitePrime K),
      (24:LocalResidue w)≠0 → (331776:LocalResidue w)≠0 → (191102976:LocalResidue w)≠0 →
      N<Nat.card (LocalResidue w) →
      ∀ (a : Fin 20→LocalIntegers w),
      integralPolynomialValue w (quadricDiscriminantPolynomial ℤ) a≠0 →
      ∀ {S : Type} [Fintype S]
      (G : S→Matrix (Fin 2) (Fin 2) (LocalField w))
      (H : S→Matrix (Fin 4) (Fin 4) (LocalField w)),
      (∀ s t,s.det*t.det=1→quadricVectorTransform ((LocalIntegers w).subtype ∘ a) s t=
        (LocalIntegers w).subtype ∘ a→∃ i : S,∃ z z' : LocalField w,
          z≠0 ∧ z'≠0 ∧ s=z • G i ∧ t=z' • H i) →
      Finite (smoothAdmissibleQuadricCosets w a) ∧
      Nat.card (smoothAdmissibleQuadricCosets w a)≤C*Fintype.card S :=
  smoothAdmissibleQuadricCosets_card finite

end SelmerRank.QuadricTorus
