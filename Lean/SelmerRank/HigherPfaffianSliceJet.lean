import SelmerRank.HigherPfaffianTraceLift

/-! Truncation to the constant and linear terms of a polynomial path,
with coefficients in an arbitrary commutative ring. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Polynomial TrivSqZeroExt Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
variable {R : Type} [CommRing R]

def sliceJet (R : Type) [CommRing R] : R[X] →+* TrivSqZeroExt R R :=
  Polynomial.eval₂RingHom (inlHom R R) (inr 1)

theorem slice_jet_C (x : R) : sliceJet R (C x) = inl x :=
  RingHom.congr_fun (Polynomial.eval₂RingHom_comp_C (inlHom R R) (inr 1)) x

theorem slice_jet_X : sliceJet R X = inr 1 := by
  exact Polynomial.eval₂_X _ _

theorem slice_jet_fst (p : R[X]) : (sliceJet R p).fst = p.coeff 0 := by
  have h : (fstHom R R R).toRingHom.comp (sliceJet R) = constantCoeff := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [slice_jet_C]
    · simp [slice_jet_X]
  exact RingHom.congr_fun h p

theorem slice_jet_kernel (p : R[X]) (h : sliceJet R p = 0) : X^2 ∣ p := by
  obtain ⟨q,rfl⟩ := X_dvd_iff.mpr ((slice_jet_fst p).symm.trans (by rw [h]; rfl))
  rw [map_mul,slice_jet_X] at h
  have hq : q.coeff 0 = 0 := by
    rw [←slice_jet_fst q]
    simpa [snd_mul,smul_eq_mul] using congrArg TrivSqZeroExt.snd h
  obtain ⟨r,rfl⟩ := X_dvd_iff.mpr hq
  rw [pow_two,←mul_assoc]
  exact dvd_mul_right _ _


theorem slice_substitution_injective (φ : R[X] →+* R[X]) (hx : φ X = X)
    (hc : ∀ p, (φ p).coeff 0 = p.coeff 0) : Function.Injective φ := by
  apply (injective_iff_map_eq_zero φ).mpr
  intro p hp
  have h (d : ℕ) : ∀ q : R[X], φ q = 0 → q.coeff d = 0 := by
    induction d with
    | zero =>
      intro q hq
      rw [←hc q,hq,coeff_zero]
    | succ d ih =>
      intro q hq
      obtain ⟨r,rfl⟩ := X_dvd_iff.mpr ((hc q).symm.trans (by rw [hq,coeff_zero]))
      rw [map_mul,hx] at hq
      have hr : φ r = 0 := isRegular_X.left (hq.trans (mul_zero X).symm)
      rw [coeff_X_mul,ih r hr]
  exact Polynomial.ext fun d => (h d p hp).trans (coeff_zero _).symm


abbrev SliceRing (R : Type) [CommRing R] := MvPolynomial (Fin 50) R

def sliceSubstitution (Z : Fin 50 → (SliceRing R)[X]) : (SliceRing R)[X] →+* (SliceRing R)[X] :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    (fun i => C (MvPolynomial.X i) + X * Z i)) X

theorem slice_substitution_X (Z : Fin 50 → (SliceRing R)[X]) : sliceSubstitution Z X = X :=
  Polynomial.eval₂_X _ _

theorem slice_substitution_C (Z : Fin 50 → (SliceRing R)[X]) (r : R) :
    sliceSubstitution Z (C (MvPolynomial.C r)) = C (MvPolynomial.C r) := by
  unfold sliceSubstitution
  rw [coe_eval₂RingHom,eval₂_C,MvPolynomial.eval₂Hom_C]
  rfl

theorem slice_substitution_var (Z : Fin 50 → (SliceRing R)[X]) (i : Fin 50) :
    sliceSubstitution Z (C (MvPolynomial.X i)) = C (MvPolynomial.X i) + X * Z i := by
  unfold sliceSubstitution
  rw [coe_eval₂RingHom,eval₂_C,MvPolynomial.eval₂Hom_X']

theorem slice_substitution_const (Z : Fin 50 → (SliceRing R)[X]) :
    constantCoeff.comp (sliceSubstitution Z) = constantCoeff := by
  apply Polynomial.ringHom_ext
  · intro p
    have he : ((constantCoeff.comp (sliceSubstitution Z)).comp C) = RingHom.id (SliceRing R) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [slice_substitution_C]
      · intro i
        simp [slice_substitution_var]
    exact (RingHom.congr_fun he p).trans (by simp)
  · simp [slice_substitution_X]

theorem slice_substitution_inj (Z : Fin 50 → (SliceRing R)[X]) :
    Function.Injective (sliceSubstitution Z) :=
  slice_substitution_injective _ (slice_substitution_X Z)
    (fun p => RingHom.congr_fun (slice_substitution_const Z) p)


def sliceLine (s : Fin 50 → R) (i : Fin 50) : (SliceRing R)[X] :=
  C (MvPolynomial.C (s i)) + X * (C (MvPolynomial.X i) - C (MvPolynomial.C (s i)))

def sliceEval (v : Fin 50 → (SliceRing R)[X]) : SliceRing R →+* (SliceRing R)[X] :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) v

theorem slice_line_eval (s : Fin 50 → R) (P : SliceRing R) :
    (sliceEval (sliceLine s) P).eval 1 = P := by
  have he : (Polynomial.evalRingHom 1).comp (sliceEval (sliceLine s)) = RingHom.id (SliceRing R) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [sliceEval]
    · intro i
      simp [sliceEval,sliceLine]
  exact RingHom.congr_fun he P

theorem slice_line_lift (s : Fin 50 → R) (v : Fin 50 → (SliceRing R)[X])
    (h : ∀ i, sliceJet (SliceRing R) (v i) = sliceJet (SliceRing R) (sliceLine s i)) :
    ∃ Z : Fin 50 → (SliceRing R)[X], (sliceSubstitution Z).comp (sliceEval (sliceLine s)) = sliceEval v := by
  have hd : ∀ i, X^2 ∣ v i - sliceLine s i := fun i =>
    slice_jet_kernel _ (by rw [map_sub,h i,sub_self])
  choose Z hZ using hd
  refine ⟨Z,?_⟩
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [sliceEval,slice_substitution_C]
  · intro i
    simp only [RingHom.comp_apply,sliceEval,MvPolynomial.eval₂Hom_X']
    rw [sub_eq_iff_eq_add.mp (hZ i)]
    simp only [sliceLine,map_add,map_sub,map_mul,slice_substitution_C,slice_substitution_X,
      slice_substitution_var]
    ring

theorem slice_line_zero (s : Fin 50 → R) (v : Fin 50 → (SliceRing R)[X])
    (h : ∀ i, sliceJet (SliceRing R) (v i) = sliceJet (SliceRing R) (sliceLine s i))
    (P : SliceRing R) (hp : sliceEval v P = 0) : P = 0 := by
  obtain ⟨Z,hz⟩ := slice_line_lift s v h
  have he : sliceEval (sliceLine s) P = 0 := (slice_substitution_inj Z)
    ((RingHom.congr_fun hz P).trans (hp.trans (map_zero _).symm))
  rw [←slice_line_eval s P,he,eval_zero]


def nodeTangent (A : Fin 50 → R) (G H : Matrix (Fin 5) (Fin 5) R) (i : Fin 50) : R :=
  let p := pfaffianTorusIndex i
  matrixSpanTangent (pfaffianCoordinateMatrices A) G H p.1 p.2.1 p.2.2

theorem node_action_jet (A b : Fin 50 → R) (G H : Matrix (Fin 5) (Fin 5) R) (i : Fin 50) :
    let v := (fun j => inl (A j)) + (fun j => inr (b j))
    let w := pfaffianActionMatrix (dualMatrix 1 G) (dualMatrix 1 H) *ᵥ v
    (w i).fst = A i ∧ (w i).snd = nodeTangent A G H i + b i := by
  intro v w
  let C₀ := pfaffianActionMatrix (dualMatrix 1 G) (dualMatrix 1 H)
  have h₀ : C₀.map (fstHom R R R).toRingHom = 1 := by
    unfold C₀
    rw [pfaffianActionMatrix_map]
    change pfaffianActionMatrix 1 1 = _
    ext j k
    rw [← show (pfaffianActionMatrix (1 : Matrix (Fin 5) (Fin 5) R) 1 *ᵥ Pi.single k 1) j =
      pfaffianActionMatrix 1 1 j k by simp, pfaffianActionMatrix_mulVec]
    simp only [matrixSpanPolynomial,transpose_one,Matrix.one_mul,Matrix.mul_one,Matrix.one_apply,
      ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    fin_cases j <;> simp [pfaffianCoordinateMatrices,pfaffianCoordinateEntry,
      pfaffianTorusIndex,pfaffianIndexPair,Pi.single_apply]
  constructor
  · have he : (fun j => (v j).fst) = A := by funext j; simp [v]
    change (fstHom R R R).toRingHom ((C₀ *ᵥ v) i) = _
    rw [RingHom.map_mulVec,h₀,one_mulVec]
    exact congrFun he i
  · have h₁ : ((C₀ *ᵥ (fun j => inl (A j))) i).snd = nodeTangent A G H i := by
      have ha : pfaffianCoordinateMatrices (fun k => inlHom R R (A k)) =
          fun k => dualMatrix (pfaffianCoordinateMatrices A k) 0 := by
        funext k
        rw [pfaffianCoordinateMatrices_map]
        rfl
      change ((pfaffianActionMatrix (dualMatrix 1 G) (dualMatrix 1 H) *ᵥ
        (fun k => inlHom R R (A k))) i).snd = _
      rw [pfaffianActionMatrix_mulVec]
      simp only [ha]
      exact matrixSpan_dual _ _ _ _ _ _
    have h₂ : ((C₀ *ᵥ (fun j => inr (b j))) i).snd = b i := by
      rw [Matrix.mulVec,dotProduct,snd_sum]
      have hc (j : Fin 50) : (C₀ i j).fst = (1 : Matrix (Fin 50) (Fin 50) R) i j :=
        congrFun (congrFun h₀ i) j
      simp only [snd_mul,fst_inr,snd_inr,hc,MulOpposite.op_zero,zero_smul,add_zero,smul_eq_mul]
      exact congrFun (one_mulVec b) i
    change ((C₀ *ᵥ v) i).snd = _
    unfold v
    rw [Matrix.mulVec_add,Pi.add_apply,snd_add,h₁,h₂]

theorem slice_action_jet (z : Fin 5 → R)
    (G H : Matrix (Fin 5) (Fin 5) R) (i : Fin 50) :
    let A := traceSlice (0 : Fin 5 → R)
    let b := traceSliceIncrement z
    let v := traceSlice (fun k => inr (z k) : Fin 5 → TrivSqZeroExt R R)
    let p := pfaffianTorusIndex i
    let w := pfaffianActionMatrix (dualMatrix 1 G) (dualMatrix 1 H) *ᵥ v
    (w i).fst = A i ∧
      (w i).snd = matrixSpanTangent (pfaffianCoordinateMatrices A) G H p.1 p.2.1 p.2.2 + b i := by
  intro A b v p w
  have hv : v = (fun j => inl (A j)) + (fun j => inr (b j)) := by
    funext j
    fin_cases j <;> simp [v,b,A,traceSlice,traceSliceIncrement]
  dsimp only [w]
  rw [hv]
  exact node_action_jet A b G H i

def sliceDirection (u : R) (i : Fin 50) : SliceRing R :=
  MvPolynomial.C u * (MvPolynomial.X i - MvPolynomial.C (traceSlice 0 i))

def slicePerturbation (A : Matrix (Fin 5) (Fin 5) R) : Matrix (Fin 5) (Fin 5) R[X] :=
  1 + (X : R[X]) • A.map C

theorem slice_perturbation_jet (A : Matrix (Fin 5) (Fin 5) R) :
    (slicePerturbation A).map (sliceJet R) = dualMatrix 1 A := by
  rw [←dualMatrix_perturb]
  apply Matrix.ext
  intro i j
  simp only [slicePerturbation,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    map_add,map_mul,slice_jet_X,slice_jet_C]
  rw [Matrix.one_apply,Matrix.one_apply]
  split <;> simp

def slicePath (u : R) : Fin 50 → (SliceRing R)[X] :=
  pfaffianActionMatrix (slicePerturbation (traceLiftLeft (sliceDirection u)))
    (slicePerturbation (traceLiftRight (sliceDirection u))) *ᵥ
    traceSlice (fun k => X * C (traceLiftSlice (sliceDirection u) k))

theorem slice_path_jet (u : R) (hu : 5 * u = 1) (i : Fin 50) :
    sliceJet (SliceRing R) (slicePath u i) =
      sliceJet (SliceRing R) (sliceLine (traceSlice 0) i) := by
  let y := sliceDirection u
  let A := SliceRing R
  have h := slice_action_jet (traceLiftSlice y) (traceLiftLeft y) (traceLiftRight y) i
  have he := trace_lift_identity y i
  have hz : (sliceJet A) ∘ traceSlice (fun k => X * C (traceLiftSlice y k)) =
      traceSlice (fun k => inr (traceLiftSlice y k) : Fin 5 → TrivSqZeroExt A A) := by
    rw [show (sliceJet A) ∘ _ = _ from trace_slice_map _ _]
    apply congrArg traceSlice
    funext k
    rw [map_mul,slice_jet_X,slice_jet_C,inr_mul_inl]
    simp
  unfold slicePath
  rw [RingHom.map_mulVec,pfaffianActionMatrix_map,slice_perturbation_jet,slice_perturbation_jet,hz]
  apply TrivSqZeroExt.ext
  · rw [h.1]
    simp only [sliceLine,map_add,map_mul,map_sub,slice_jet_X,slice_jet_C,fst_add,fst_mul,
      fst_inl,fst_inr,zero_mul,add_zero]
    symm
    refine (congrFun (trace_slice_map MvPolynomial.C (0 : Fin 5 → R)) i).trans ?_
    exact congrFun (congrArg traceSlice (show (fun _ : Fin 5 => MvPolynomial.C (0:R)) = 0 by funext k; simp)) i
  · rw [h.2,he]
    simp only [sliceLine,map_add,map_mul,map_sub,slice_jet_X,slice_jet_C,snd_add,snd_mul,
      snd_sub,snd_inl,snd_inr,fst_inr,fst_sub,fst_inl,smul_eq_mul,
      zero_mul,sub_self,zero_add]
    unfold y sliceDirection
    rw [←mul_assoc,←map_ofNat MvPolynomial.C,←map_mul,hu,map_one,one_mul]
    simp


theorem slice_path_zero (u : R) (hu : 5 * u = 1) (P : SliceRing R) (h : sliceEval (slicePath u) P = 0) :
    P = 0 :=
  slice_line_zero (traceSlice 0) _ (slice_path_jet u hu) P h

theorem slice_path_injective (u : R) (hu : 5 * u = 1) : Function.Injective (sliceEval (slicePath u)) :=
  (injective_iff_map_eq_zero _).mpr (fun P => slice_path_zero u hu P)

end SelmerRank.HigherRecord
