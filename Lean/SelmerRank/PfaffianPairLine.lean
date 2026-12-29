import SelmerRank.PfaffianRelativePair

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 1024
set_option Elab.async false
noncomputable section
open Matrix Polynomial
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F]

def pfaffianMatrixLine (g : Matrix (Fin 5) (Fin 5) F) : Matrix (Fin 5) (Fin 5) F[X] :=
  fun i j=>C ((1 : Matrix (Fin 5) (Fin 5) F) i j)+X*C (g i j-(1 : Matrix (Fin 5) (Fin 5) F) i j)

theorem pfaffianMatrixLine_eval (g : Matrix (Fin 5) (Fin 5) F) (t : F) :
    (pfaffianMatrixLine g).map (evalRingHom t)=1+t • (g-1) := by
  ext i j
  simp [pfaffianMatrixLine,Matrix.map_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]

theorem pfaffianMatrixLine_eval_zero (g : Matrix (Fin 5) (Fin 5) F) :
    (pfaffianMatrixLine g).map (evalRingHom 0)=1 := by
  rw [pfaffianMatrixLine_eval,zero_smul,add_zero]

theorem pfaffianMatrixLine_eval_one (g : Matrix (Fin 5) (Fin 5) F) :
    (pfaffianMatrixLine g).map (evalRingHom 1)=g := by
  rw [pfaffianMatrixLine_eval,one_smul,add_comm,sub_add_cancel]

theorem pfaffianMatrixLine_det_ne_zero (g : Matrix (Fin 5) (Fin 5) F) :
    (pfaffianMatrixLine g).det≠0 := by
  intro h
  have hh := congrArg (evalRingHom (0:F)) h
  rw [map_zero] at hh
  have he : (evalRingHom (0:F)) (pfaffianMatrixLine g).det=
      ((pfaffianMatrixLine g).map (evalRingHom 0)).det := (evalRingHom (0:F)).map_det _
  rw [he] at hh
  rw [pfaffianMatrixLine_eval_zero,det_one] at hh
  exact one_ne_zero hh

def pfaffianLineVector (a : Fin 50→F) (g h : Matrix (Fin 5) (Fin 5) F) : Fin 50→F[X] :=
  pfaffianActionMatrix (pfaffianMatrixLine g) (pfaffianMatrixLine h) *ᵥ (fun i=>C (a i))

def pfaffianMatrixCharacter {T : Type} [CommRing T] (g h : Matrix (Fin 5) (Fin 5) T) : T :=
  g.det*h.det^2

def pfaffianLineCharacter (g h : Matrix (Fin 5) (Fin 5) F) : F[X] :=
  pfaffianMatrixCharacter (pfaffianMatrixLine g) (pfaffianMatrixLine h)

theorem pfaffianLineCharacter_eval (g h : Matrix (Fin 5) (Fin 5) F) (t : F) :
    eval t (pfaffianLineCharacter g h)=
      ((pfaffianMatrixLine g).map (evalRingHom t)).det*
        ((pfaffianMatrixLine h).map (evalRingHom t)).det^2 := by
  unfold pfaffianLineCharacter pfaffianMatrixCharacter
  change (evalRingHom t) ((pfaffianMatrixLine g).det*(pfaffianMatrixLine h).det^2)=_
  rw [map_mul,map_pow]
  have he (M : Matrix (Fin 5) (Fin 5) F[X]) :
      (evalRingHom t) M.det=(M.map (evalRingHom t)).det := (evalRingHom t).map_det _
  rw [he,he]

theorem pfaffianLineCharacter_zero (g h : Matrix (Fin 5) (Fin 5) F) :
    eval 0 (pfaffianLineCharacter g h)=1 := by
  rw [pfaffianLineCharacter_eval,pfaffianMatrixLine_eval_zero,pfaffianMatrixLine_eval_zero]
  simp

theorem pfaffianLineCharacter_one (g h : Matrix (Fin 5) (Fin 5) F) :
    eval 1 (pfaffianLineCharacter g h)=g.det*h.det^2 := by
  rw [pfaffianLineCharacter_eval,pfaffianMatrixLine_eval_one,pfaffianMatrixLine_eval_one]

theorem pfaffianLineCharacter_ne_zero (g h : Matrix (Fin 5) (Fin 5) F) :
    pfaffianLineCharacter g h≠0 := by
  intro hz
  have he := pfaffianLineCharacter_zero g h
  rw [hz,eval_zero] at he
  exact zero_ne_one he

theorem pfaffianLineVector_eval (a : Fin 50→F) (g h : Matrix (Fin 5) (Fin 5) F) (t : F) :
    (fun i=>eval t (pfaffianLineVector a g h i))=
      pfaffianActionMatrix ((pfaffianMatrixLine g).map (evalRingHom t))
        ((pfaffianMatrixLine h).map (evalRingHom t)) *ᵥ a := by
  funext i
  unfold pfaffianLineVector
  change (evalRingHom t) ((pfaffianActionMatrix (pfaffianMatrixLine g) (pfaffianMatrixLine h) *ᵥ
    (fun i=>C (a i))) i)=_
  rw [(evalRingHom t).map_mulVec,pfaffianActionMatrix_map]
  have hc : (evalRingHom t : F[X]→+*F) ∘ (fun i=>C (a i))=a := funext fun i=>eval_C
  rw [hc]

theorem pfaffianLineVector_zero (a : Fin 50→F) (g h : Matrix (Fin 5) (Fin 5) F) :
    (fun i=>eval 0 (pfaffianLineVector a g h i))=a := by
  rw [pfaffianLineVector_eval,pfaffianMatrixLine_eval_zero,pfaffianMatrixLine_eval_zero,
    pfaffianActionMatrix_one_field,one_mulVec]

theorem pfaffianLineVector_one (a : Fin 50→F) (g h : Matrix (Fin 5) (Fin 5) F) :
    (fun i=>eval 1 (pfaffianLineVector a g h i))=pfaffianActionMatrix g h *ᵥ a := by
  rw [pfaffianLineVector_eval,pfaffianMatrixLine_eval_one,pfaffianMatrixLine_eval_one]

theorem pfaffianPair_transform_difference {R T : Type} [CommRing R] [CommRing T] [IsDomain T] [CharZero T]
    (hInv : FisherPfaffianRelativeInvariantInput)
    (c4 c6 : MvPolynomial (Fin 50) ℤ) (s : ℤ)
    (hrel : c4^3-c6^2=MvPolynomial.C (54*s)*pfaffianDiscriminantPolynomial)
    (φ : R→+*T) (a : Fin 50→R) (g h : Matrix (Fin 5) (Fin 5) T)
    (hg : g.det≠0) (hh : h.det≠0)
    (b : Fin 50→T) (χ : T)
    (hb : b = pfaffianActionMatrix g h *ᵥ (fun i=>φ (a i)))
    (hχ : χ=pfaffianMatrixCharacter g h) :
    (pfaffianInvariantEval c4 b)^3-(pfaffianInvariantEval c6 b)^2=
      φ ((pfaffianInvariantEval c4 a)^3-(pfaffianInvariantEval c6 a)^2)*(χ^2)^6 := by
  subst b χ
  unfold pfaffianMatrixCharacter
  rw [map_sub,map_pow,map_pow,pfaffianInvariantEval_map,pfaffianInvariantEval_map,
    pfaffianInvariantEval_relation c4 c6 s hrel,pfaffianInvariantEval_relation c4 c6 s hrel,
    pfaffianActionMatrix_charZero_relative hInv _ g h hg hh]
  ring

variable [CharZero F]

theorem pfaffianActionMatrix_relative_map {R T : Type} [CommRing R] [CommRing T] [IsDomain T] [CharZero T]
    (hInv : FisherPfaffianRelativeInvariantInput)
    (φ : R→+*T) (a : Fin 50→R) (g h : Matrix (Fin 5) (Fin 5) T)
    (hg : g.det≠0) (hh : h.det≠0)
    (b : Fin 50→T) (χ : T)
    (hb : b = pfaffianActionMatrix g h *ᵥ (fun i=>φ (a i)))
    (hχ : χ=pfaffianMatrixCharacter g h) :
    pfaffianDiscriminant b=χ^12*φ (pfaffianDiscriminant a) := by
  subst b χ
  unfold pfaffianMatrixCharacter
  rw [pfaffianDiscriminant_map,pfaffianActionMatrix_charZero_relative hInv _ g h hg hh]

theorem pfaffianLineDiscriminant (hInv : FisherPfaffianRelativeInvariantInput) (a : Fin 50→F)
    (g h : Matrix (Fin 5) (Fin 5) F) :
    pfaffianDiscriminant (pfaffianLineVector a g h)=
      (pfaffianLineCharacter g h)^12*C (pfaffianDiscriminant a) :=
  pfaffianActionMatrix_relative_map hInv C a (pfaffianMatrixLine g) (pfaffianMatrixLine h)
    (pfaffianMatrixLine_det_ne_zero g) (pfaffianMatrixLine_det_ne_zero h)
    (pfaffianLineVector a g h) (pfaffianLineCharacter g h)
    (by unfold pfaffianLineVector; rfl) (by unfold pfaffianLineCharacter; rfl)

theorem pfaffianPair_diff_ne
    (c4 c6 : MvPolynomial (Fin 50) ℤ) (s : ℤ) (hs : s=1∨s= -1)
    (hrel : c4^3-c6^2=MvPolynomial.C (54*s)*pfaffianDiscriminantPolynomial)
    (a : Fin 50→F) (hD : pfaffianDiscriminant a≠0) :
    (pfaffianInvariantEval c4 a)^3-(pfaffianInvariantEval c6 a)^2≠0 := by
  rw [pfaffianInvariantEval_relation c4 c6 s hrel]
  exact mul_ne_zero (by rcases hs with rfl|rfl <;> norm_num) hD

theorem pfaffianPair_relative_nonsingular (hInv : FisherPfaffianRelativeInvariantInput)
    (c4 c6 : MvPolynomial (Fin 50) ℤ) (s : ℤ) (hs : s=1∨s= -1)
    (hrel : c4^3-c6^2=MvPolynomial.C (54*s)*pfaffianDiscriminantPolynomial)
    (a : Fin 50→F) (g h : Matrix (Fin 5) (Fin 5) F) (hD : pfaffianDiscriminant a≠0) :
    let b := pfaffianActionMatrix g h *ᵥ a
    pfaffianInvariantEval c4 b=(g.det*h.det^2)^4*pfaffianInvariantEval c4 a ∧
      pfaffianInvariantEval c6 b=(g.det*h.det^2)^6*pfaffianInvariantEval c6 a := by
  let b := pfaffianLineVector a g h
  let χ := pfaffianLineCharacter g h
  let d := (pfaffianInvariantEval c4 a)^3-(pfaffianInvariantEval c6 a)^2
  let P := pfaffianInvariantEval c4 b
  let Q := pfaffianInvariantEval c6 b
  have hd : d≠0 := pfaffianPair_diff_ne c4 c6 s hs hrel a hD
  have hχ0 : eval 0 χ=1 := pfaffianLineCharacter_zero g h
  have hχ1 : eval 1 χ=g.det*h.det^2 := pfaffianLineCharacter_one g h
  have hχne : χ≠0 := pfaffianLineCharacter_ne_zero g h
  have he : P^3-Q^2=C d*(χ^2)^6 :=
    pfaffianPair_transform_difference hInv c4 c6 s hrel C a
      (pfaffianMatrixLine g) (pfaffianMatrixLine h)
      (pfaffianMatrixLine_det_ne_zero g) (pfaffianMatrixLine_det_ne_zero h) b χ
      (by unfold b pfaffianLineVector; rfl) (by unfold χ pfaffianLineCharacter; rfl)
  have hvalues := mordellPolynomial_relative_evaluation P Q χ d hd hχ0 hχne he
  have hb0 : (fun i=>eval 0 (b i))=a := pfaffianLineVector_zero a g h
  have hb1 : (fun i=>eval 1 (b i))=pfaffianActionMatrix g h *ᵥ a := pfaffianLineVector_one a g h
  have hP (t : F) : eval t P=pfaffianInvariantEval c4 (fun i=>eval t (b i)) :=
    pfaffianInvariantEval_map c4 (evalRingHom t) b
  have hQ (t : F) : eval t Q=pfaffianInvariantEval c6 (fun i=>eval t (b i)) :=
    pfaffianInvariantEval_map c6 (evalRingHom t) b
  rw [hP 0,hP 1,hQ 0,hQ 1,hb0,hb1,hχ1] at hvalues
  exact hvalues

end SelmerRank
