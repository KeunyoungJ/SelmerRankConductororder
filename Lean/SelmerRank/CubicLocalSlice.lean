import SelmerRank.CubicLocalChange
import SelmerRank.CubicArchFlex
import SelmerRank.CubicSectionBridge

/-!
Affine slices through soluble cubic orbits. The slope model varies in A and
q at fixed p. Its invariant pair is (A,q²-p³-Ap), with Jacobian 2q.
The case q = 0 belongs to the flex orbit.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set NumberField Filter MvPolynomial TrivSqZeroExt
open scoped Classical NumberField MatrixGroups Topology ENNReal BigOperators

namespace SelmerRank.CubicLocalSlice
open CubicArchVolume TernaryCubic

section Algebra

variable {R S : Type} [CommRing R] [CommRing S]

def slope (p : R) (s : Fin 2 → R) : Fin 10 → R :=
  ![0,0,-1,1,0,-p,0,-p,-2*s 1,-(p^2+s 0)]

def slopeRaw (p : R) (x : Axis → R) :=
  cubicActionMatrix (mat (x ∘ Sum.inl)) *ᵥ slope p (x ∘ Sum.inr)

theorem slopeRaw_map (φ : R →+* S) (p : R) (x : Axis → R) (i : Fin 10) :
    φ (slopeRaw p x i) = slopeRaw (φ p) (φ ∘ x) i := by
  have h : φ ∘ slope p (x ∘ Sum.inr) = slope (φ p) ((φ ∘ x) ∘ Sum.inr) := by
    funext j
    fin_cases j <;> simp [slope,map_ofNat]
  unfold slopeRaw
  rw [φ.map_mulVec,cubicActionMatrix_map,mat_map,h]
  rfl

theorem slopeRaw_base (p : R) (s : Fin 2 → R) : slopeRaw p (base s) = slope p s := by
  change cubicActionMatrix (mat 0) *ᵥ _ = _
  rw [mat_zero,cubicActionMatrix_one,one_mulVec]
  rfl

def rawCenter (p : R) (s : Fin 2 → R) (u : Axis → R) : Fin 10 → R :=
  let t := u ∘ Sum.inl
  let k := p^2+s 0
  let q := s 1
  ![-t 6,2*t 3-t 7,-2*t 0-2*p*t 6,t 0+2*t 4-p*t 6,
    -2*t 1+2*t 5-2*p*t 3-4*q*t 6-2*p*t 7,
    -2*t 2-p*t 0-2*q*t 3-3*k*t 6,t 1-p*t 7,t 2-2*p*t 4-4*q*t 7,
    -p*t 1-2*p*t 5-2*q*t 4-3*k*t 7-2*u (.inr 1),-p*t 2-2*q*t 5-u (.inr 0)]

theorem slopeRaw_dual (p : R) (s : Fin 2 → R) (u : Axis → R) (i : Fin 10) :
    (slopeRaw (inlHom R R p) (dualVector (base s) u) i).snd = rawCenter p s u i := by
  let M := tangent (u ∘ Sum.inl)
  let P := MvPolynomial (Fin 3) R
  let φ : TrivSqZeroExt R R→+*TrivSqZeroExt P P := dualRingMap (C : R→+*P)
  let g (j : Fin 3) : TrivSqZeroExt P P := TrivSqZeroExt.inl (X j)
  let f (j : Fin 3) : MvPolynomial (Fin 3) (TrivSqZeroExt R R) :=
    ∑ l : Fin 3,C (dualCubicMatrix M j l)*X l
  let h (j : Fin 3) : TrivSqZeroExt P P := eval₂ φ g (f j)
  have hcomp (j : Fin 3) :
      (h j).fst=X j ∧ (h j).snd=∑ l : Fin 3,C (M j l)*X l := by
    constructor
    · change (eval₂Hom φ g (f j)).fst=_
      simp only [f,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X']
      change (∑ l : Fin 3,φ (dualCubicMatrix M j l)*g l).fst=_
      rw [show ((∑ l : Fin 3,φ (dualCubicMatrix M j l)*g l).fst)=
        (∑ l : Fin 3,(φ (dualCubicMatrix M j l)*g l).fst) by
          change (TrivSqZeroExt.fstHom P P P) (∑ l : Fin 3,φ (dualCubicMatrix M j l)*g l)=_
          exact map_sum (TrivSqZeroExt.fstHom P P P) (fun l : Fin 3=>φ (dualCubicMatrix M j l)*g l) Finset.univ]
      simp only [TrivSqZeroExt.fst_mul,g,TrivSqZeroExt.fst_inl]
      simp only [φ,dualRingMap_fst]
      change (∑ l : Fin 3,C (dualCubicMatrix M j l).fst*X l)=X j
      simp_rw [(dualCubicMatrix_components M _ _).1]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        simp [Ne.symm hl]
      · simp
    · change (eval₂Hom φ g (f j)).snd=_
      simp only [f,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X']
      change (∑ l : Fin 3,φ (dualCubicMatrix M j l)*g l).snd=_
      rw [show ((∑ l : Fin 3,φ (dualCubicMatrix M j l)*g l).snd)=
        (∑ l : Fin 3,(φ (dualCubicMatrix M j l)*g l).snd) by
          change (TrivSqZeroExt.sndHom P P) (∑ l : Fin 3,φ (dualCubicMatrix M j l)*g l)=_
          exact map_sum (TrivSqZeroExt.sndHom P P) (fun l : Fin 3=>φ (dualCubicMatrix M j l)*g l) Finset.univ]
      simp only [TrivSqZeroExt.snd_mul,g,TrivSqZeroExt.fst_inl,TrivSqZeroExt.snd_inl,
        smul_zero,zero_add,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op]
      change (∑ l : Fin 3,C (dualCubicMatrix M j l).snd*X l)=_
      simp_rw [(dualCubicMatrix_components M _ _).2]
  let a := slope (inlHom R R p) (dualVector (base s) u ∘ Sum.inr)
  have he : (eval₂ φ g (bind₁ f (ternaryCubicOfCoeffs a))).snd =
      ternaryCubicOfCoeffs (rawCenter p s u) := by
    change (eval₂Hom φ g (bind₁ f _)).snd=_
    rw [eval₂Hom_bind₁]
    change (eval₂Hom φ h _).snd=_
    have hf : (2 : TrivSqZeroExt P P).fst = 2 := by rw [←one_add_one_eq_two]; simp; exact one_add_one_eq_two
    have hs : (2 : TrivSqZeroExt P P).snd = 0 := by rw [←one_add_one_eq_two]; simp
    simp [ternaryCubicOfCoeffs,a,slope,rawCenter,φ,pow_succ,smul_eq_mul,hf,hs,
      MulOpposite.smul_eq_mul_unop,hcomp,Fin.sum_univ_three,map_ofNat,M,tangent,base]
    simp [dualVector]
    ring
  rw [slopeRaw,mat_dual,cubicActionMatrix_mulVec,←dualPolynomial_snd_coeff]
  change ((eval₂ φ g (bind₁ f _)).snd).coeff (cubicCoefficientMonomial i) = _
  rw [he,ternaryCubicOfCoeffs_coeff]

end Algebra

variable {F : Type} [NontriviallyNormedField F]

theorem slopeRaw_jet (p : F) (x : Axis → F) (i : Fin 10) :
    QuarticJet x (fun y => slopeRaw p y i)
      (fun u => (slopeRaw (inlHom F F p) (dualVector x u) i).snd) := by
  have h := polynomialJet x (slopeRaw (C p) X i)
  have hf (y : Axis → F) : eval y (slopeRaw (C p) X i) = slopeRaw p y i := by
    rw [slopeRaw_map,eval_C,show eval y ∘ X = y from funext fun j => eval_X j]
  have hd (u : Axis → F) : eval₂ (inlHom F F) (dualVector x u) (slopeRaw (C p) X i) =
      slopeRaw (inlHom F F p) (dualVector x u) i := by
    change eval₂Hom (inlHom F F) (dualVector x u) _ = _
    rw [slopeRaw_map,eval₂Hom_C,show eval₂Hom (inlHom F F) (dualVector x u) ∘ X = dualVector x u from
      funext fun j => eval₂Hom_X' _ _ j]
  simp only [hf,hd] at h
  exact h

def slopeChart (p : F) (x : Axis → F) (i : Axis) :=
  (den x)⁻¹ * slopeRaw p x (cubicAugmentIndex i)

def slopeD (p : F) (x u : Axis → F) (i : Axis) :=
  (den x)⁻¹ * (slopeRaw (inlHom F F p) (dualVector x u) (cubicAugmentIndex i)).snd +
    slopeRaw p x (cubicAugmentIndex i) * (-(den x ^ 2)⁻¹ * (den (dualVector x u)).snd)

theorem slope_derivative (p : F) (x : Axis → F) (hd : den x ≠ 0) :
    ∃ L : (Axis → F) →L[F] (Axis → F), HasStrictFDerivAt (slopeChart p) L x ∧
      ∀ u, L u = slopeD p x u := by
  have h (i : Axis) : QuarticJet x (fun y => slopeChart p y i) (fun u => slopeD p x u i) :=
    ((den_jet x).inv hd).mul (slopeRaw_jet p x (cubicAugmentIndex i))
  unfold QuarticJet at h
  choose L hL he using h
  exact ⟨ContinuousLinearMap.pi L,hasStrictFDerivAt_pi.mpr hL,fun u => funext fun i => he i u⟩

def center (p : F) (s : Fin 2 → F) (u : Axis → F) : Fin 10 → F :=
  let t := u ∘ Sum.inl
  let k := p^2+s 0
  let q := s 1
  ![-t 6,2*t 3-t 7,-t 0+t 4-2*p*t 6,t 4-p*t 6,
    -2*t 1+2*t 5-2*p*t 3-4*q*t 6-2*p*t 7,
    -2*t 2+p*t 4-2*q*t 3-3*k*t 6,t 1-p*t 7,t 2+p*(t 0-t 4)-4*q*t 7,
    -p*t 1-2*p*t 5+2*q*t 0-3*k*t 7-2*u (.inr 1),
    -p*t 2-2*q*t 5+k*(t 0+t 4)-u (.inr 0)]

theorem slopeD_base (p : F) (s : Fin 2 → F) (u : Axis → F) :
    slopeD p (base s) u = center p s u ∘ cubicAugmentIndex := by
  funext j
  obtain ⟨i,rfl⟩ := cubicAugmentIndex.symm.surjective j
  simp only [slopeD,Function.comp_apply,cubicAugmentIndex.apply_symm_apply,
    slopeRaw_base,den_base,den_dual,slopeRaw_dual]
  fin_cases i <;> simp [center,rawCenter,slope] <;> ring

def slopeTop (p : F) (s : Fin 2 → F) : Matrix (Fin 8) (Fin 8) F :=
  fun i j => center p s (Pi.single (.inl j) 1) (![0,1,2,3,4,5,6,7] i)

def slopeRows : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective ![0,3,2,5,7,1,6,4] (by decide)

def slopeCols : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective ![6,4,0,7,2,3,1,5] (by decide)

theorem det_norm_perm {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n F)
    (σ τ : Equiv.Perm n) : ‖(M.submatrix σ τ).det‖ = ‖M.det‖ := by
  rw [show M.submatrix σ τ = (M.submatrix σ id).submatrix id τ from rfl,
    det_permute',det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with k|k <;> simp [h,k]

theorem slopeTop_det (p : F) (s : Fin 2 → F) :
    ‖(slopeTop p s).det‖ = ‖(36 : F) * s 1‖ := by
  let D := slopeTop p s
  let E := D.updateRow 5 (D 5 + (2:F) • D 7)
  let M := E.updateRow 5 (E 5 + s 1 • E 1)
  let N := M.submatrix slopeRows slopeCols
  have hu : N.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals
      simp [N,M,E,D,slopeTop,Matrix.updateRow_apply,slopeRows,slopeCols,Equiv.ofBijective,
        center,Pi.single_apply]
    all_goals ring
  have hd : N.det = -(36 * s 1) := by
    rw [Matrix.det_of_isLowerTriangular _ hu]
    norm_num [Fin.prod_univ_succ,N,M,E,D,slopeTop,Matrix.updateRow_apply,slopeRows,slopeCols,
      Equiv.ofBijective,center,Pi.single_apply]
    ring
  have he := det_norm_perm M slopeRows slopeCols
  rw [hd,Matrix.det_updateRow_add_smul_self E (by decide : (5:Fin 8) ≠ 1),
    Matrix.det_updateRow_add_smul_self D (by decide : (5:Fin 8) ≠ 7),norm_neg] at he
  exact he.symm

def slopeIndex : Axis ≃ Fin 10 :=
  Equiv.ofBijective (Sum.elim ![0,1,2,3,4,5,6,7] ![8,9]) (by decide)

theorem slope_center_det (p : F) (s : Fin 2 → F) (L : (Axis → F) →L[F] (Axis → F))
    (hL : ∀ u, L u = slopeD p (base s) u) : ‖L.det‖ = ‖(36:F)‖ * ‖2 * s 1‖ := by
  let B : Matrix (Fin 2) (Fin 8) F :=
    fun i j => center p s (Pi.single (.inl j) 1) (![8,9] i)
  let σ := slopeIndex.trans cubicAugmentIndex.symm
  have h : (LinearMap.toMatrix' L.toLinearMap).submatrix σ id =
      fromBlocks (slopeTop p s) 0 B !![0,-2;-1,0] := by
    ext i j
    rw [Matrix.submatrix_apply,LinearMap.toMatrix'_apply]
    change L (Pi.single j 1) (cubicAugmentIndex.symm (slopeIndex i)) = _
    rw [hL,slopeD_base,Function.comp_apply,Equiv.apply_symm_apply]
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change center p s (Pi.single (.inr j) 1) (![0,1,2,3,4,5,6,7] i) = 0
        fin_cases i <;> simp [center,Pi.single_apply]
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change center p s (Pi.single (.inr j) 1) (![8,9] i) = (!![0,-2;-1,0] : Matrix (Fin 2) (Fin 2) F) i j
        fin_cases i <;> fin_cases j <;> simp [center]
  change ‖LinearMap.det L.toLinearMap‖ = _
  rw [←LinearMap.det_toMatrix',←det_norm_perm _ σ (Equiv.refl _)]
  change ‖((LinearMap.toMatrix' L.toLinearMap).submatrix σ id).det‖ = _
  rw [h,det_fromBlocks_zero₁₂,norm_mul,slopeTop_det,Matrix.det_fin_two]
  simp [norm_mul]
  ring

abbrev Family (F : Type) [Field F] := (Fin 2 → F) → TernaryCubic F

def orbit (f : Family F) (x : Axis → F) : Axis → F :=
  ((f (x ∘ Sum.inr)).transform (mat (x ∘ Sum.inl))).coordinates ∘ cubicAugmentIndex

def translate (G : Mat F) (f : Family F) : Family F :=
  fun s => (f s).transform G

def Jac (f : Family F) (s : Fin 2 → F) (c : ℝ) : Prop :=
  ∃ L : (Axis → F) →L[F] (Axis → F), HasStrictFDerivAt (orbit f) L (base s) ∧ ‖L.det‖ = c

theorem slope_jac (p : F) (s : Fin 2 → F) :
    Jac (fun t => slopeModel (t 0) p (t 1)) s (‖(36:F)‖ * ‖2 * s 1‖) := by
  have he : orbit (fun t => slopeModel (t 0) p (t 1)) = slopeChart p := by
    funext x i
    rw [orbit,Function.comp_apply,CubicSiegel.transform_coordinates,slopeModel,coordinates_ofCoordinates]
    rfl
  obtain ⟨L,hL,hl⟩ := slope_derivative p (base s) (by simp)
  exact ⟨L,by rw [he]; exact hL,slope_center_det _ _ _ hl⟩

theorem model_jac (s : Fin 2 → F) : Jac model s ‖(36:F)‖ := by
  have he : orbit (model (F:=F)) = chart :=
    funext fun x => (funext (chart_eq_coordinates x)).symm
  obtain ⟨L,hL,hl⟩ := chart_jacobian (base s) (by simp)
  exact ⟨L,by rw [he]; exact hL,by simp [hl]⟩

def flipIndex : Equiv.Perm Axis :=
  Equiv.sumCongr (Equiv.ofBijective ![0,3,6,1,4,7,2,5] (by decide)) (Equiv.refl _)

def flip : (Axis → F) →L[F] (Axis → F) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (flipIndex i))

theorem flip_mat (x : Axis → F) : mat (flip x ∘ Sum.inl) = (mat (x ∘ Sum.inl))ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem flip_det : ‖(flip (F:=F)).det‖ = 1 := by
  have he : LinearMap.toMatrix' (flip (F:=F)).toLinearMap =
      (1 : Matrix Axis Axis F).submatrix flipIndex id := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change (Pi.single j 1 : Axis → F) (flipIndex i) = (1 : Matrix Axis Axis F) (flipIndex i) j
    simp [Pi.single_apply,Matrix.one_apply]
  change ‖LinearMap.det (flip (F:=F)).toLinearMap‖ = _
  rw [←LinearMap.det_toMatrix',he]
  simpa using det_norm_perm (1 : Matrix Axis Axis F) flipIndex (Equiv.refl _)

theorem norm_comp (L M : (Axis → F) →L[F] (Axis → F)) :
    ‖(L.comp M).det‖ = ‖L.det‖ * ‖M.det‖ := by
  change ‖LinearMap.det (L.toLinearMap.comp M.toLinearMap)‖ = _
  rw [LinearMap.det_comp,norm_mul]

section Transport
variable [CompleteSpace F]

theorem orbit_jacobian (f : Family F) (x : Axis → F) (c : ℝ)
    (hf : Jac f (x ∘ Sum.inr) c) (hd : den x ≠ 0) :
    ∃ L : (Axis → F) →L[F] (Axis → F), HasStrictFDerivAt (orbit f) L x ∧
      ‖L.det‖ * ‖den x ^ 3‖ = c := by
  let M := mat (x ∘ Sum.inl)
  let s := x ∘ Sum.inr
  have hm : M 2 2 = 1 := by simp [M,mat,tangent]
  have he : entry M (base s) = M := by
    change mat 0 * _ = _
    rw [mat_zero,one_mul]
  obtain ⟨U,hU,hu⟩ := move_derivative M hm s
  have hdU : U.det = den x ^ 3 := move_det M hm U hu
  have hun : IsUnit (LinearMap.det U.toLinearMap) :=
    isUnit_iff_ne_zero.mpr (hdU.trans_ne (pow_ne_zero _ hd))
  let A := (LinearMap.equivOfIsUnitDet hun).toContinuousLinearEquiv
  have hA : (A : (Axis → F) →L[F] (Axis → F)) = U :=
    ContinuousLinearMap.ext (fun u => LinearMap.equivOfIsUnitDet_apply hun u)
  rw [←hA] at hU
  let R := (A.symm : (Axis → F) →L[F] (Axis → F))
  let g := hU.localInverse (move M) A (base s)
  have ex : move M (base s) = x := move_base x
  have eg : g x = base s := ex ▸ hU.localInverse_apply_image
  have hg : HasStrictFDerivAt g R x := ex ▸ hU.to_localInverse
  obtain ⟨L,hL,hc⟩ := hf
  have hL' : HasStrictFDerivAt (orbit f) L (g x) := by rw [eg]; exact hL
  have ho : orbit f =ᶠ[𝓝 x] action M ∘ orbit f ∘ g := by
    have hp : ContinuousAt (fun y => entry M y 2 2) (base s) :=
      (entry_jet M s 2 2).choose_spec.1.hasFDerivAt.continuousAt
    have hne : ∀ᶠ y in 𝓝 x, entry M (g y) 2 2 ≠ 0 := by
      rw [←eg] at hp
      apply (hp.comp hg.hasFDerivAt.continuousAt).eventually_ne
      change entry M (g x) 2 2 ≠ 0
      rw [eg,he,hm]
      exact one_ne_zero
    have hi : ∀ᶠ y in 𝓝 x, move M (g y) = y := ex ▸ hU.eventually_right_inverse
    filter_upwards [hne,hi] with y hy hiy
    change orbit f y = action M (orbit f (g y))
    conv_lhs => rw [←hiy]
    rw [orbit,orbit,action_apply,transform_mul,move_mat M _ hy]
    have hh : (entry M (g y) 2 2)⁻¹ • entry M (g y) =
        ((entry M (g y) 2 2)⁻¹ • (1 : Mat F)) * entry M (g y) := by rw [Matrix.smul_mul,one_mul]
    rw [hh,←transform_mul,transform_scalar _ _ (inv_ne_zero hy)]
    rfl
  refine ⟨_,((action M).hasStrictFDerivAt.comp x (hL'.comp x hg)).congr_of_eventuallyEq ho.symm,?_⟩
  have hr : ‖R.det‖ * ‖den x ^ 3‖ = 1 := by
    have h : R.comp U = ContinuousLinearMap.id F (Axis → F) := by
      rw [←hA]
      exact ContinuousLinearMap.ext (fun u => A.symm_apply_apply u)
    rw [←hdU,←norm_comp,h]
    change ‖LinearMap.det (LinearMap.id : (Axis → F) →ₗ[F] (Axis → F))‖ = _
    rw [LinearMap.det_id,norm_one]
  rw [norm_comp,norm_comp,action_det M hd,norm_one,one_mul,hc,mul_assoc,hr,mul_one]

omit [CompleteSpace F] in
theorem flip_base (s : Fin 2 → F) : flip (base s) = base s := by
  funext i
  cases i <;> rfl

theorem jac_normalized (G : Mat F) (hG : G.det ≠ 0) (hm : G 2 2 = 1)
    (f : Family F) (s : Fin 2 → F) (c : ℝ) (hj : Jac f s c) :
    Jac (translate G f) s c := by
  let D := (flip (F:=F)) ∘ move Gᵀ ∘ flip
  have he : entry Gᵀ (base s) = Gᵀ := by
    change mat 0 * _ = _
    rw [mat_zero,one_mul]
  have hh (x : Axis → F) (h : entry Gᵀ (flip x) 2 2 ≠ 0) :
      mat (D x ∘ Sum.inl) = (entry Gᵀ (flip x) 2 2)⁻¹ • (G * mat (x ∘ Sum.inl)) := by
    unfold D
    rw [Function.comp_apply,Function.comp_apply,flip_mat,move_mat _ _ h,
      Matrix.transpose_smul,entry,flip_mat,Matrix.transpose_mul,Matrix.transpose_transpose,
      Matrix.transpose_transpose]
  have hm' : entry Gᵀ (flip (base s)) 2 2 = 1 := by rw [flip_base,he]; exact hm
  have hx : mat (D (base s) ∘ Sum.inl) = G := by
    rw [hh _ (hm'.trans_ne one_ne_zero),hm',inv_one,one_smul]
    change _ * mat 0 = _
    rw [mat_zero,mul_one]
  have hd : den (D (base s)) = G.det := congrArg Matrix.det hx
  obtain ⟨T,hT,ht⟩ := orbit_jacobian f (D (base s)) c hj (hd.trans_ne hG)
  obtain ⟨U,hU,hu⟩ := move_derivative Gᵀ hm s
  have hU' : HasStrictFDerivAt (move Gᵀ) U (flip (base s)) := by rw [flip_base]; exact hU
  have hD := (flip (F:=F)).hasStrictFDerivAt.comp (base s)
    (hU'.comp (base s) (flip (F:=F)).hasStrictFDerivAt)
  have ho : orbit (translate G f) =ᶠ[𝓝 (base s)] orbit f ∘ D := by
    have hp : ContinuousAt (fun y => entry Gᵀ y 2 2) (flip (base s)) := by
      rw [flip_base]
      exact (entry_jet Gᵀ s 2 2).choose_spec.1.hasFDerivAt.continuousAt
    filter_upwards [(hp.comp flip.continuous.continuousAt).eventually_ne
      (y:=0) (hm'.trans_ne one_ne_zero)] with y hy
    change orbit (translate G f) y = orbit f (D y)
    rw [orbit,translate,transform_mul,orbit,hh y hy]
    let hs := (entry Gᵀ (flip y) 2 2)⁻¹
    rw [show hs • (G * mat (y ∘ Sum.inl)) = (hs • (1 : Mat F)) * (G * mat (y ∘ Sum.inl)) by
      rw [Matrix.smul_mul,one_mul],←transform_mul (f (D y ∘ Sum.inr)),
      transform_scalar _ hs (inv_ne_zero hy)]
    rfl
  refine ⟨_,(hT.comp (base s) hD).congr_of_eventuallyEq ho.symm,?_⟩
  rw [norm_comp,norm_comp,norm_comp,flip_det,one_mul,mul_one,move_det Gᵀ hm U hu,det_transpose,←hd]
  exact ht

theorem jac_translate (G : Mat F) (hG : G.det ≠ 0) :
    ∀ f : Family F, ∀ s c, Jac f s c → Jac (translate G f) s c := by
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun g => ∀ f : Family F, ∀ s c, Jac f s c → Jac (translate g f) s c) G hG
  · intro d hd f s c hf
    have hn : d 2 ≠ 0 := by
      rw [Matrix.det_diagonal] at hd
      exact (Finset.prod_ne_zero_iff.mp hd) 2 (Finset.mem_univ _)
    let M := (d 2)⁻¹ • diagonal d
    have hm : M 2 2 = 1 := by simp [M,inv_mul_cancel₀ hn]
    have hm' : M.det ≠ 0 := by
      simp only [M,Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hn)) hd
    have he : translate M f = translate (diagonal d) f := by
      funext y
      rw [translate,translate,show M = ((d 2)⁻¹ • (1 : Mat F)) * diagonal d by
          rw [Matrix.smul_mul,one_mul],←transform_mul,transform_scalar _ _ (inv_ne_zero hn)]
    rw [←he]
    exact jac_normalized _ hm' hm _ _ _ hf
  · intro t
    apply jac_normalized _ (by simp)
    have ht := t.hij
    by_cases he : t.i = 2
    · simp [Matrix.TransvectionStruct.toMatrix,Matrix.transvection,he,
        show t.j ≠ 2 from fun h => ht (he.trans h.symm)]
    · simp [Matrix.TransvectionStruct.toMatrix,Matrix.transvection,he]
  · intro g h _ _ hg hh f s c hf
    have he : translate (g*h) f = translate h (translate g f) := by
      funext y
      simp only [translate,transform_mul]
    rw [he]
    exact hh _ _ _ (hg _ _ _ hf)

end Transport

inductive Slice (F : Type) where
  | flex
  | slope (p : F)

namespace Slice

def family : Slice F → Family F
  | .flex => model
  | .slope p => fun s => slopeModel (s 0) p (s 1)

def parameters : Slice F → (Fin 2 → F) → Fin 2 → F
  | .flex => quarticTrivialParameterMap
  | .slope p => quarticPointYParameterMap p

def jac : Slice F → (Fin 2 → F) → F
  | .flex => fun _ => 1
  | .slope _ => fun s => 2 * s 1

def full (m : Slice F) (G H : Mat F) (x : Axis → F) : Axis → F :=
  action H (orbit (translate G m.family) x)

def imageSet (m : Slice F) (G H : Mat F) (D : Set (Fin 8 → F)) (S : Set (Fin 2 → F)) :=
  coeffs '' (m.full G H '' rectangle D S)

theorem coordinates (m : Slice F) (G H : Mat F) (x : Axis → F) :
    coeffs (m.full G H x) =
      (((m.family (x ∘ Sum.inr)).transform G).transform (mat (x ∘ Sum.inl) * H)).coordinates := by
  rw [full,orbit,translate,action_apply,transform_mul,CubicArchVolume.coeffs,Function.comp_assoc,
    Equiv.self_comp_symm,Function.comp_id]

theorem soluble (m : Slice F) (s : Fin 2 → F) : (m.family s).HasPoint := by
  refine ⟨![0,1,0],fun h => one_ne_zero (congrFun h 1 : (1:F) = 0),?_⟩
  change (m.family s).evalAt 0 1 0 = 0
  cases m with
  | flex => simp [family,model,evalAt_ofCoordinates,cubicWeierstrassCoordinates]
  | slope p => simp [family,slopeModel_eval]

theorem central (m : Slice F) (s : Fin 2 → F) :
    Jac m.family s (‖(36:F)‖ * ‖m.jac s‖) := by
  cases m with
  | flex => simpa [family,jac] using model_jac s
  | slope p => exact slope_jac p s

theorem full_derivative [CompleteSpace F] (m : Slice F) (G H : Mat F)
    (hG : G.det ≠ 0) (hH : H.det ≠ 0) (x : Axis → F) (hd : ‖den x‖ = 1) :
    ∃ L : (Axis → F) →L[F] (Axis → F), HasStrictFDerivAt (m.full G H) L x ∧
      ‖L.det‖ = ‖(36:F)‖ * ‖m.jac (x ∘ Sum.inr)‖ := by
  have hj := jac_translate G hG _ _ _ (m.central (x ∘ Sum.inr))
  obtain ⟨L,hL,hl⟩ := orbit_jacobian _ x _ hj (norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero))
  rw [norm_pow,hd,one_pow,mul_one] at hl
  refine ⟨_,(action H).hasStrictFDerivAt.comp x hL,?_⟩
  rw [norm_comp,action_det H hH,norm_one,one_mul,hl]

theorem parameter_derivative (m : Slice F) (s : Fin 2 → F) :
    ∃ L : (Fin 2 → F) →L[F] (Fin 2 → F), HasStrictFDerivAt m.parameters L s ∧
      L.det = m.jac s := by
  cases m with
  | flex => exact quarticTrivialParameterMap_hasStrictFDerivAt s
  | slope p => exact quarticPointYParameterMap_hasStrictFDerivAt p s

variable [CharZero F] {K : Type} [Field K] [NumberField K]

theorem pair_family (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (m : Slice F) (G : Mat F) (hG : G.det ≠ 0) (s : Fin 2 → F) :
    pair (((m.family s).transform G).coordinates) = m.parameters s := by
  cases m with
  | flex => exact pair_model v hInv s G hG
  | slope p =>
    obtain ⟨ha,hb⟩ := ternaryCubicTransform_invariants v hInv (slopeModel (s 0) p (s 1)) G hG
    obtain ⟨h4,h6⟩ := slopeModel_invariants (s 0) p (s 1)
    obtain ⟨hA,hB⟩ := ternaryCubicExplicitInvariant_eval (slopeModel (s 0) p (s 1)).coordinates
    rw [pair,family,ha,hb,hA,hB,h4,h6,parameters,quarticPointYParameterMap]
    funext i
    fin_cases i <;> simp <;> field_simp <;> ring

theorem invariants (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (m : Slice F) (G H : Mat F) (hG : G.det ≠ 0) (hH : H.det ≠ 0)
    (x : Axis → F) (hd : den x ≠ 0) :
    pair (coeffs (m.full G H x)) = m.parameters (x ∘ Sum.inr) := by
  rw [m.coordinates,transform_mul]
  exact m.pair_family v hInv _ (by rw [det_mul,det_mul]; exact mul_ne_zero hG (mul_ne_zero hd hH)) _

theorem exists_center (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic F) (hp : f.HasPoint) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0) :
    ∃ (m : Slice F) (s : Fin 2 → F) (G : Mat F),
      G.det ≠ 0 ∧ m.jac s ≠ 0 ∧ (m.family s).transform G = f := by
  suffices ∃ (m : Slice F) (s : Fin 2 → F) (g : Mat F),
      g.det ≠ 0 ∧ m.jac s ≠ 0 ∧ f.transform g = m.family s by
    obtain ⟨m,s,g,hg,hj,he⟩ := this
    refine ⟨m,s,g⁻¹,by rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero hg,hj,?_⟩
    rw [←he,transform_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),transform_one]
  have hflex (g : Mat F) (hg : g.det ≠ 0) (A B : F)
      (he : f.transform g = ofCoordinates (ternaryCubicWeierstrass A B)) :
      ∃ (m : Slice F) (s : Fin 2 → F) (g : Mat F),
        g.det ≠ 0 ∧ m.jac s ≠ 0 ∧ f.transform g = m.family s := by
    obtain ⟨w,hw⟩ := cubicSection_sign A B
    refine ⟨.flex,![A,B],g*w.val,by rw [det_mul]; exact mul_ne_zero hg w.det_ne_zero,
      one_ne_zero,?_⟩
    rw [←transform_mul,he,hw]
    rfl
  obtain ⟨g,hg,he⟩ := soluble_normalForm v hInv f hp hd
  rcases he with ⟨A,B,he⟩|⟨A,p,q,he⟩
  · exact hflex g hg A B he
  by_cases hq : q = 0
  · subst q
    obtain ⟨u,hu,he'⟩ := ArchFlex.slope_zero_transform A p
    have hgu : (g*u).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hg hu
    have hh : 3*p^2+A ≠ 0 := by
      intro h
      have hn := (transform_disc v hInv f (g*u) hgu).trans_ne hd
      rw [←transform_mul,he,he',pointed,coordinates_ofCoordinates] at hn
      exact hn (ternaryCubicDiscriminant_zero_line _ rfl rfl rfl h)
    obtain ⟨w,hw,A',B',hw'⟩ := flex_normalize (3*p^2+A) (3*p) 1 0 hh
    apply hflex (g*u*w) (by rw [det_mul]; exact mul_ne_zero hgu hw) A' B'
    rw [←transform_mul,←transform_mul,he,he',hw']
  · exact ⟨.slope p,![A,q],g,hg,mul_ne_zero (by norm_num) hq,he⟩

end Slice

open CubicLocalChange
variable {K : Type} [Field K] [NumberField K] {v : FinitePrime K}

def integralImage (v : FinitePrime K) (m : Slice (LocalField v)) (G H : Mat (LocalField v))
    (D : Set (Fin 8 → LocalField v)) (S : Set (Fin 2 → LocalField v)) :=
  (fun x : Fin 10 → LocalIntegers v => fun i => (x i : LocalField v)) ⁻¹' m.imageSet G H D S

structure Piece (v : FinitePrime K) (m : Slice (LocalField v))
    (G H : Mat (LocalField v))
    (D : Set (Fin 8 → LocalField v)) (S : Set (Fin 2 → LocalField v)) (d : ℝ) : Prop where
  detG : G.det≠0
  detH : H.det≠0
  openD : IsOpen D
  compactD : IsCompact D
  openS : IsOpen S
  compactS : IsCompact S
  unitD : ∀ t∈D, ‖(mat t).det‖=1
  pos : 0<d
  jacS : ∀ s∈S, ‖m.jac s‖=d
  injS : InjOn m.parameters S
  injChart : InjOn (m.full G H) (rectangle D S)

namespace Piece
variable {v : FinitePrime K}
variable {m : Slice (LocalField v)}
    {G H : Mat (LocalField v)}
    {D : Set (Fin 8 → LocalField v)} {S : Set (Fin 2 → LocalField v)} {d : ℝ}
    (h : Piece v m G H D S d)


theorem parameter_continuous (m : Slice (LocalField v)) : Continuous m.parameters :=
  continuous_iff_continuousAt.mpr fun s => (m.parameter_derivative s).choose_spec.1.continuousAt

include h

theorem den_ne (x : Axis → LocalField v) (hx : x ∈ rectangle D S) : den x ≠ 0 :=
  norm_ne_zero_iff.mp ((h.unitD _ hx.1).trans_ne one_ne_zero)

theorem compact_region : IsCompact (m.imageSet G H D S) := by
  let e := Homeomorph.sumPiEquivProdPi (Fin 8) (Fin 2) (fun _ => LocalField v)
  have hk : IsCompact (rectangle D S) := e.isCompact_preimage.mpr (h.compactD.prod h.compactS)
  have hcont : ContinuousOn (m.full G H) (rectangle D S) := fun x hx =>
    (m.full_derivative G H h.detG h.detH x (h.unitD _ hx.1)).choose_spec.1.continuousAt.continuousWithinAt
  exact (hk.image_of_continuousOn hcont).image (by unfold CubicArchVolume.coeffs; fun_prop)

theorem parameter_mass
    {T : Set (Fin 2 → LocalField v)} (hT : T ⊆ S) (hm : MeasurableSet T) :
    localFieldVectorHaar v 2 (m.parameters '' T) = ENNReal.ofReal d * localFieldVectorHaar v 2 T := by
  refine change_of_variables v h.openS h.compactS h.injS h.pos ?_ hT hm
  intro s hs
  obtain ⟨L,hL,he⟩ := m.parameter_derivative s
  exact ⟨L,hL,by rw [he,h.jacS _ hs]⟩

theorem subregion_mass
    {T : Set (Fin 2 → LocalField v)} (hT : T ⊆ S) (hm : MeasurableSet T) :
    localFieldVectorHaar v 10 (m.imageSet G H D T) =
      ENNReal.ofReal ‖(36:LocalField v)‖ * localFieldVectorHaar v 8 D *
        localFieldVectorHaar v 2 (m.parameters '' T) := by
  let e := Homeomorph.sumPiEquivProdPi (Fin 8) (Fin 2) (fun _ => LocalField v)
  have ho : IsOpen (rectangle D S) := (h.openD.prod h.openS).preimage e.continuous
  have hk : IsCompact (rectangle D S) := e.isCompact_preimage.mpr (h.compactD.prod h.compactS)
  have hsub : rectangle D T ⊆ rectangle D S := fun _ hx => ⟨hx.1,hT hx.2⟩
  have hp : 0 < ‖(36 : LocalField v)‖ * d := mul_pos (norm_pos_iff.mpr (by norm_num)) h.pos
  have hv := change_of_variables v ho hk h.injChart hp (by
    intro x hx
    obtain ⟨L,hL,hdet⟩ := m.full_derivative G H h.detG h.detH x (h.unitD _ hx.1)
    exact ⟨L,hL,by rw [hdet,h.jacS _ hx.2]⟩)
    hsub (rectangle_measurable h.openD.measurableSet hm)
  change QuarticArchChart.vector (localFieldHaar v) 10 (coeffs '' _) = _
  rw [coeffs_mass]
  change productHaar v Axis _ = _
  rw [hv,rectangle_mass,ENNReal.ofReal_mul (norm_nonneg _),h.parameter_mass hT hm]
  ac_rfl

theorem region_slice (hInv : FisherCubicDiscriminantInvariant v) (A : Set (Fin 2 → LocalField v)) :
    m.imageSet G H D S ∩ pair ⁻¹' A =
      m.imageSet G H D (S ∩ m.parameters ⁻¹' A) := by
  have he (x : Axis → LocalField v) (hx : x ∈ rectangle D S) :
      pair (coeffs (m.full G H x))=m.parameters (x ∘ Sum.inr) :=
    m.invariants v hInv G H h.detG h.detH x (h.den_ne x hx)
  ext y
  constructor
  · rintro ⟨⟨z,⟨x,hx,rfl⟩,rfl⟩,ha⟩
    exact ⟨_,⟨x,⟨hx.1,hx.2,by rwa [Set.mem_preimage,←he x hx]⟩,rfl⟩,rfl⟩
  · rintro ⟨z,⟨x,hx,rfl⟩,rfl⟩
    have hx' : x ∈ rectangle D S := ⟨hx.1,hx.2.1⟩
    exact ⟨⟨_,⟨x,hx',rfl⟩,rfl⟩,by rw [Set.mem_preimage,he x hx']; exact hx.2.2⟩


theorem projection (hInv : FisherCubicDiscriminantInvariant v) :
    Measure.map pair ((localFieldVectorHaar v 10).restrict (m.imageSet G H D S)) =
      (ENNReal.ofReal ‖(36:LocalField v)‖ * localFieldVectorHaar v 8 D) •
        (localFieldVectorHaar v 2).restrict (m.parameters '' S) := by
  ext A hA
  have hp := pair_continuous (F:=LocalField v) |>.measurable
  rw [Measure.map_apply hp hA,Measure.restrict_apply (hA.preimage hp),
    inter_comm,h.region_slice hInv A,h.subregion_mass inter_subset_left
      (h.openS.measurableSet.inter (hA.preimage (parameter_continuous m).measurable)),
    Set.image_inter_preimage,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hA,
    inter_comm]

theorem integral_map (hInv : FisherCubicDiscriminantInvariant v)
    (hi : ∀ y ∈ m.imageSet G H D S, ∀ i, y i ∈ LocalIntegers v) :
    Measure.map (vectorPair v) ((localVectorHaar v 10).restrict (integralImage v m G H D S)) =
      (ENNReal.ofReal ‖(36 : LocalField v)‖ * localFieldVectorHaar v 8 D) •
        (localFieldVectorHaar v 2).restrict (m.parameters '' S) := by
  have hv : Measurable (vectorPair v) := pair_continuous.measurable.comp
    (show Measurable (fun x : Fin 10 → LocalIntegers v => fun i => (x i : LocalField v)) by fun_prop)
  rw [←h.projection hInv]
  ext A hA
  have hp := pair_continuous (F:=LocalField v) |>.measurable
  rw [Measure.map_apply hv hA,Measure.map_apply hp hA,Measure.restrict_apply (hA.preimage hv),
    Measure.restrict_apply (hA.preimage hp)]
  exact localFieldVectorHaar_integral v 10 _ ((hA.preimage hp).inter h.compact_region.isClosed.measurableSet)
    (fun x hx => hi x hx.2)

theorem weighted_map (hInv : FisherCubicDiscriminantInvariant v)
    (hi : ∀ y ∈ m.imageSet G H D S, ∀ i, y i ∈ LocalIntegers v)
    (a : IntegralContent K) (w : ℝ)
    (hw : ∀ x ∈ integralImage v m G H D S, cubicVectorPlaceWeight v a x = w) :
    Measure.map (vectorPair v)
      (((localVectorHaar v 10).restrict (integralImage v m G H D S)).withDensity
        (fun x => ENNReal.ofReal (cubicVectorPlaceWeight v a x))) =
      (ENNReal.ofReal w * ENNReal.ofReal ‖(36 : LocalField v)‖ * localFieldVectorHaar v 8 D) •
        (localFieldVectorHaar v 2).restrict (m.parameters '' S) := by
  have hm : MeasurableSet (integralImage v m G H D S) :=
    h.compact_region.isClosed.measurableSet.preimage
      (show Measurable (fun x : Fin 10 → LocalIntegers v => fun i => (x i : LocalField v)) by fun_prop)
  have hv : Measurable (vectorPair v) := pair_continuous.measurable.comp
    (show Measurable (fun x : Fin 10 → LocalIntegers v => fun i => (x i : LocalField v)) by fun_prop)
  have hcon : (fun x => ENNReal.ofReal (cubicVectorPlaceWeight v a x)) =ᵐ[
      (localVectorHaar v 10).restrict (integralImage v m G H D S)] (fun _ => ENNReal.ofReal w) :=
    (ae_restrict_mem hm).mono (fun x hx => congrArg ENNReal.ofReal (hw x hx))
  rw [withDensity_congr_ae hcon,withDensity_const,Measure.map_smul _ hv.aemeasurable,
    h.integral_map hInv hi,smul_smul,mul_assoc]


omit h

theorem section_neighborhood (m : Slice (LocalField v))
    {s : Fin 2 → LocalField v} (hj : m.jac s ≠ 0)
    {U : Set (Fin 2 → LocalField v)} (hU : U ∈ 𝓝 s) :
    ∃ S ⊆ U, s ∈ S ∧ IsOpen S ∧ IsCompact S ∧
      (∀ z∈S, ‖m.jac z‖=‖m.jac s‖) ∧ InjOn m.parameters S ∧ IsOpen (m.parameters '' S) := by
  have hc : Continuous m.jac := by cases m <;> simp only [Slice.jac] <;> fun_prop
  have hn := QuarticLocalChartPiece.norm_level_open hc (norm_ne_zero_iff.mpr hj)
  obtain ⟨e,hs,he⟩ := QuarticChartFamily.open_chart_of_det (m.parameter_derivative s) hj
  obtain ⟨S,hsub,hS,hopen,hcpt⟩ := localFieldVector_compact_open_nhds v
    (inter_mem hU (inter_mem (hn.mem_nhds (show s ∈ _ from rfl)) (e.open_source.mem_nhds hs)))
  have heS : S ⊆ e.source := fun _ hz => (hsub hz).2.2
  rw [←he]
  exact ⟨S,fun _ hz => (hsub hz).1,hS,hopen,hcpt,fun _ hz => (hsub hz).2.1,
    e.injOn.mono heS,e.isOpen_image_of_subset_source hopen heS⟩


theorem exists_piece (x : Axis → LocalField v)
    (hG : G.det ≠ 0) (hH : H.det ≠ 0)
    (hd : ‖den x‖ = 1) (hj : m.jac (x ∘ Sum.inr) ≠ 0)
    {U : Set (Axis → LocalField v)} (hU : U ∈ 𝓝 x) :
    ∃ D S, x ∈ rectangle D S ∧ rectangle D S ⊆ U ∧
      Piece v m G H D S ‖m.jac (x ∘ Sum.inr)‖ ∧ IsOpen (m.parameters '' S) := by
  obtain ⟨L,hL,he⟩ := m.full_derivative G H hG hH x hd
  have hn : L.det ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne
    (mul_pos (norm_pos_iff.mpr (by norm_num)) (norm_pos_iff.mpr hj)).ne')
  obtain ⟨f,hx,hf⟩ := QuarticChartFamily.open_chart_of_det ⟨L,hL,rfl⟩ hn
  let e := Homeomorph.sumPiEquivProdPi (Fin 8) (Fin 2) (fun _ => LocalField v)
  have nh : e.symm ⁻¹' (U ∩ f.source) ∈ 𝓝 (e x) := by
    apply e.symm.continuous.continuousAt.preimage_mem_nhds
    rw [e.symm_apply_apply]
    exact inter_mem hU (f.open_source.mem_nhds hx)
  obtain ⟨D₀,hD₀,S₀,hS₀,hs⟩ := mem_nhds_prod_iff.mp nh
  have hn := QuarticLocalChartPiece.norm_level_open
    (mat_continuous (F:=LocalField v)).matrix_det one_ne_zero
  obtain ⟨D,hsD,hxD,hoD,hcD⟩ := localFieldVector_compact_open_nhds v
    (inter_mem hD₀ (hn.mem_nhds (show (e x).1 ∈ _ from hd)))
  obtain ⟨S,hsS,hxS,hoS,hcS,hjS,hiS,hpS⟩ := section_neighborhood m hj hS₀
  have hsub : rectangle D S ⊆ U ∩ f.source := by
    intro z hz
    have hz' : e.symm (e z) ∈ U ∩ f.source := hs (show e z ∈ D₀ ×ˢ S₀ from
      ⟨(hsD hz.1).1, hsS hz.2⟩)
    rwa [e.symm_apply_apply] at hz'
  refine ⟨D,S,⟨hxD,hxS⟩,hsub.trans inter_subset_left,⟨hG,hH,hoD,hcD,hoS,hcS,
    fun _ ht => (hsD ht).2,norm_pos_iff.mpr hj,hjS,hiS,?_⟩,hpS⟩
  rw [←hf]
  exact f.injOn.mono (hsub.trans inter_subset_right)

theorem shrink (h : Piece v m G H D S d)
    {D' : Set (Fin 8 → LocalField v)} {S' : Set (Fin 2 → LocalField v)}
    (hD : D' ⊆ D) (oD : IsOpen D') (cD : IsCompact D')
    (hS : S' ⊆ S) (oS : IsOpen S') (cS : IsCompact S') :
    Piece v m G H D' S' d :=
  ⟨h.detG,h.detH,oD,cD,oS,cS,fun _ ht => h.unitD _ (hD ht),h.pos,
    fun _ ht => h.jacS _ (hS ht),h.injS.mono hS,
    h.injChart.mono (show rectangle D' S' ⊆ rectangle D S from fun _ hx => ⟨hD hx.1,hS hx.2⟩)⟩


end Piece
end SelmerRank.CubicLocalSlice
