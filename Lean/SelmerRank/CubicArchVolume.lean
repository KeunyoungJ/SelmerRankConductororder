import SelmerRank.CubicArchAction
import SelmerRank.CubicWindowPlace
import SelmerRank.CubicAugmentTransport
import SelmerRank.CubicInvariantTransform
import SelmerRank.QuarticChartFamily
import SelmerRank.QuarticArchChartProjection

/-!
Local volume of the cubic archimedean window in ar166, ar193 and pushforward.
The affine PGL chart fixes the bottom-right entry to 1.  Matrix coordinates
are row-major with that entry omitted.  The last two variables are the
unscaled invariants A and B.  The real and complex projection results are
unweighted.  Dividing by the local stabilizer and the fixed global window
Haar mass takes place after forming the product over infinite places.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option Elab.async false
noncomputable section
open Matrix MvPolynomial TrivSqZeroExt Set Filter
open scoped Classical BigOperators Topology

namespace SelmerRank.CubicArchVolume

abbrev Axis := Fin 8 ⊕ Fin 2

variable {R S : Type} [CommRing R] [CommRing S]

def tangent (t : Fin 8 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![t 0,t 1,t 2;t 3,t 4,t 5;t 6,t 7,0]

def mat (t : Fin 8 → R) : Matrix (Fin 3) (Fin 3) R := 1 + tangent t

def base (p : Fin 2 → R) : Axis → R := Sum.elim 0 p

def raw (x : Axis → R) := cubicActionMatrix (mat (x ∘ Sum.inl)) *ᵥ
  cubicWeierstrassCoordinates (x (.inr 0)) (x (.inr 1))

def den (x : Axis → R) := (mat (x ∘ Sum.inl)).det

theorem mat_map (φ : R →+* S) (t : Fin 8 → R) :
    (mat t).map φ = mat (φ ∘ t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,tangent]

@[simp] theorem mat_zero : mat (0 : Fin 8 → R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,tangent]

theorem raw_map (φ : R →+* S) (x : Axis → R) (i : Fin 10) :
    φ (raw x i) = raw (φ ∘ x) i := by
  have h : φ ∘ cubicWeierstrassCoordinates (x (.inr 0)) (x (.inr 1)) =
      cubicWeierstrassCoordinates (φ (x (.inr 0))) (φ (x (.inr 1))) := by
    funext j
    fin_cases j <;> simp [cubicWeierstrassCoordinates]
  unfold raw
  rw [φ.map_mulVec,cubicActionMatrix_map,mat_map,h]
  rfl

theorem den_map (φ : R →+* S) (x : Axis → R) : φ (den x) = den (φ ∘ x) := by
  unfold den
  rw [RingHom.map_det]
  exact congrArg Matrix.det (mat_map φ (x ∘ Sum.inl))

@[simp] theorem raw_base (p : Fin 2 → R) :
    raw (base p) = cubicWeierstrassCoordinates (p 0) (p 1) := by
  change cubicActionMatrix (mat 0) *ᵥ _ = _
  rw [mat_zero,cubicActionMatrix_one,one_mulVec]
  rfl

@[simp] theorem den_base (p : Fin 2 → R) : den (base p)=1 := by
  change (mat (0 : Fin 8 → R)).det=1
  rw [mat_zero,det_one]

theorem mat_dual (p : Fin 2 → R) (u : Axis → R) :
    mat (dualVector (base p) u ∘ Sum.inl) = dualCubicMatrix (tangent (u ∘ Sum.inl)) := by
  ext i j
  · rw [(dualCubicMatrix_components _ _ _).1]
    fin_cases i <;> fin_cases j <;> simp [mat,tangent,base,fst_add] <;> rfl
  · rw [(dualCubicMatrix_components _ _ _).2]
    fin_cases i <;> fin_cases j <;> simp [mat,tangent,base,snd_add] <;> rfl

theorem den_dual (p : Fin 2 → R) (u : Axis → R) :
    (den (dualVector (base p) u)).snd = u (.inl 0) + u (.inl 4) := by
  simp [den,mat_dual,Matrix.det_fin_three, (dualCubicMatrix_components _ _ _).1,
    (dualCubicMatrix_components _ _ _).2, tangent,smul_eq_mul,add_comm]

theorem raw_dual (p : Fin 2 → R) (u : Axis → R) (i : Fin 10) :
    (raw (dualVector (base p) u) i).snd =
      cubicWeierstrassTangent (p 0) (p 1) (tangent (u ∘ Sum.inl)) i +
      (cubicSectionDirections *ᵥ (u ∘ Sum.inr)) i := by
  let M := tangent (u ∘ Sum.inl)
  let q := cubicWeierstrassCoordinates (p 0) (p 1)
  let b := cubicSectionDirections *ᵥ (u ∘ Sum.inr)
  let C := cubicActionMatrix (dualCubicMatrix M)
  have h : cubicWeierstrassCoordinates (dualVector (base p) u (.inr 0))
      (dualVector (base p) u (.inr 1)) = dualVector q b := by
    rw [show dualVector q b = _ from cubicSection_dual (p 0) (p 1) (u ∘ Sum.inr)]
    congr 1 <;> exact (inl_fst_add_inr_snd_eq _).symm
  have h₀ : C.map (fstHom R R R).toRingHom = 1 := by
    unfold C
    rw [cubicActionMatrix_map,show (dualCubicMatrix M).map (fstHom R R R).toRingHom = 1 from
      Matrix.ext (fun i j => (dualCubicMatrix_components _ i j).1),cubicActionMatrix_one]
  have h₁ : ((C *ᵥ (fun j => inl (q j))) i).snd =
      cubicWeierstrassTangent (p 0) (p 1) M i := by
    unfold C
    rw [cubicActionMatrix_mulVec]
    exact cubicWeierstrassTangent_dual _ _ M i
  have h₂ : ((C *ᵥ (fun j => inr (b j))) i).snd = b i := by
    rw [Matrix.mulVec,dotProduct,snd_sum]
    have hc (j : Fin 10) : (C i j).fst=(1 : Matrix (Fin 10) (Fin 10) R) i j :=
      congrFun (congrFun h₀ i) j
    simp only [snd_mul,fst_inr,snd_inr,hc,MulOpposite.op_zero,zero_smul,add_zero,smul_eq_mul]
    exact congrFun (one_mulVec b) i
  unfold raw
  rw [mat_dual,h,show dualVector q b = (fun j => inl (q j)) + (fun j => inr (b j)) from
    funext (fun j => (inl_fst_add_inr_snd_eq (dualVector q b j)).symm),
    Matrix.mulVec_add,Pi.add_apply,snd_add]
  exact congrArg₂ (· + ·) h₁ h₂

variable {F : Type} [NontriviallyNormedField F]

theorem polynomialJet (x : Axis → F) (p : MvPolynomial Axis F) :
    QuarticJet x (fun y => eval y p)
      (fun u => (eval₂ (inlHom F F) (dualVector x u) p).snd) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C,eval₂_C]
    exact QuarticJet.const x c
  | add p q hp hq =>
    simp only [map_add,eval₂_add,snd_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X,eval₂_mul,eval₂_X,snd_mul,eval_dualVector_fst,
      smul_eq_mul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op]
    apply (hp.mul (QuarticJet.coord x i)).congr
    intro u
    change _ = eval x p * u i + _ * x i
    rw [mul_comm (x i)]

theorem raw_jet (x : Axis → F) (i : Fin 10) :
    QuarticJet x (fun y => raw y i) (fun u => (raw (dualVector x u) i).snd) := by
  have h := polynomialJet x (raw X i)
  have hf (y : Axis → F) : eval y (raw X i) = raw y i := by
    rw [raw_map,show eval y ∘ X = y from funext fun j => eval_X j]
  have hd (u : Axis → F) : eval₂ (inlHom F F) (dualVector x u) (raw X i) =
      raw (dualVector x u) i := by
    change eval₂Hom (inlHom F F) (dualVector x u) _ = _
    rw [raw_map,show eval₂Hom (inlHom F F) (dualVector x u) ∘ X = dualVector x u from
      funext fun j => eval₂Hom_X' _ _ j]
  simp only [hf,hd] at h
  exact h

theorem den_jet (x : Axis → F) :
    QuarticJet x den (fun u => (den (dualVector x u)).snd) := by
  have h := polynomialJet x (den X)
  have hf (y : Axis → F) : eval y (den X) = den y := by
    rw [den_map,show eval y ∘ X = y from funext fun j => eval_X j]
  have hd (u : Axis → F) : eval₂ (inlHom F F) (dualVector x u) (den X) =
      den (dualVector x u) := by
    change eval₂Hom (inlHom F F) (dualVector x u) _ = _
    rw [den_map,show eval₂Hom (inlHom F F) (dualVector x u) ∘ X = dualVector x u from
      funext fun j => eval₂Hom_X' _ _ j]
  simp only [hf,hd] at h
  exact h

def chart (x : Axis → F) (i : Axis) := (den x)⁻¹ * raw x (cubicAugmentIndex i)

def chartDeriv (x u : Axis → F) (i : Axis) :=
  (den x)⁻¹ * (raw (dualVector x u) (cubicAugmentIndex i)).snd +
    raw x (cubicAugmentIndex i) * (-(den x ^ 2)⁻¹ * (den (dualVector x u)).snd)

theorem chart_derivative (x : Axis → F) (hd : den x ≠ 0) :
    ∃ L : (Axis → F) →L[F] (Axis → F), HasStrictFDerivAt chart L x ∧
      ∀ u, L u = chartDeriv x u := by
  have h (i : Axis) : QuarticJet x (fun y => chart y i) (fun u => chartDeriv x u i) :=
    ((den_jet x).inv hd).mul (raw_jet x (cubicAugmentIndex i))
  unfold QuarticJet at h
  choose L hL he using h
  exact ⟨ContinuousLinearMap.pi L,hasStrictFDerivAt_pi.mpr hL,fun u => funext fun i => he i u⟩

def centerD (p : Fin 2 → F) (u : Axis → F) : Fin 10 → F :=
  ![2*u (.inl 0)-u (.inl 4),
    3*u (.inl 1),
    3*u (.inl 2)+2*p 0*u (.inl 6),
    -u (.inl 6),
    -2*u (.inl 3)+2*p 0*u (.inl 7),
    -(p 0)*u (.inl 4)+3*p 1*u (.inl 6)+u (.inr 0),
    -u (.inl 7),
    u (.inl 0)-u (.inl 4),
    p 0*u (.inl 1)-2*u (.inl 5)+3*p 1*u (.inl 7),
    p 0*u (.inl 2)-p 1*u (.inl 0)-p 1*u (.inl 4)+u (.inr 1)]

theorem chartDeriv_base (p : Fin 2 → F) (u : Axis → F) :
    chartDeriv (base p) u = centerD p u ∘ cubicAugmentIndex := by
  funext j
  obtain ⟨i,rfl⟩ := cubicAugmentIndex.symm.surjective j
  simp only [chartDeriv,Function.comp_apply,cubicAugmentIndex.apply_symm_apply,
    raw_base,den_base,den_dual,raw_dual,cubicSectionDirections_mulVec]
  fin_cases i <;> simp [centerD,cubicWeierstrassCoordinates,cubicWeierstrassTangent,tangent] <;> ring

theorem centerD_kernel [CharZero F] (p : Fin 2 → F) (u : Axis → F)
    (h : centerD p u = 0) : u = 0 := by
  have h0 : 2*u (.inl 0)-u (.inl 4)=0 := congrFun h 0
  have h1 : 3*u (.inl 1)=0 := congrFun h 1
  have h2 : 3*u (.inl 2)+2*p 0*u (.inl 6)=0 := congrFun h 2
  have h3 : -u (.inl 6)=0 := congrFun h 3
  have h4 : -2*u (.inl 3)+2*p 0*u (.inl 7)=0 := congrFun h 4
  have h5 : -(p 0)*u (.inl 4)+3*p 1*u (.inl 6)+u (.inr 0)=0 := congrFun h 5
  have h6 : -u (.inl 7)=0 := congrFun h 6
  have h7 : u (.inl 0)-u (.inl 4)=0 := congrFun h 7
  have h8 : p 0*u (.inl 1)-2*u (.inl 5)+3*p 1*u (.inl 7)=0 := congrFun h 8
  have h9 : p 0*u (.inl 2)-p 1*u (.inl 0)-p 1*u (.inl 4)+u (.inr 1)=0 := congrFun h 9
  have a : u (.inl 0)=0 := by linear_combination h0-h7
  have b : u (.inl 1)=0 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
  have e : u (.inl 4)=0 := by linear_combination h0-2*h7
  have g := neg_eq_zero.mp h3
  have k := neg_eq_zero.mp h6
  rw [g,mul_zero,add_zero] at h2
  rw [k,mul_zero,add_zero] at h4
  rw [b,k,mul_zero,mul_zero,add_zero,zero_sub] at h8
  have c := (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have d := (mul_eq_zero.mp h4).resolve_left (by norm_num)
  have f := (mul_eq_zero.mp (neg_eq_zero.mp h8)).resolve_left (by norm_num)
  simp only [a,c,e,g,mul_zero,add_zero,zero_add,sub_zero] at h5 h9
  funext i
  cases i with
  | inl j => fin_cases j <;> first | exact a | exact b | exact c | exact d | exact e | exact f | exact g | exact k
  | inr j => fin_cases j <;> first | exact h5 | exact h9

theorem local_chart [CompleteSpace F] [CharZero F] (p : Fin 2 → F) :
    ∃ U : Set (Axis → F), IsOpen U ∧ base p ∈ U ∧ InjOn chart U := by
  obtain ⟨L,hL,he⟩ := chart_derivative (base p) (by simp)
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    rw [he,chartDeriv_base] at hu
    apply centerD_kernel p
    funext i
    simpa only [Function.comp_apply,cubicAugmentIndex.apply_symm_apply,Pi.zero_apply]
      using congrFun hu (cubicAugmentIndex.symm i)
  let A := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hA : HasStrictFDerivAt chart (A : (Axis → F) →L[F] (Axis → F)) (base p) := hL
  let e := hA.toOpenPartialHomeomorph chart
  exact ⟨e.source,e.open_source,hA.mem_toOpenPartialHomeomorph_source,e.injOn⟩

theorem base_injective : Function.Injective (fun p : Fin 2 → F => chart (base p)) := by
  intro p q h
  have hf (i : Fin 10) := congrFun h (cubicAugmentIndex.symm i)
  simp only [chart,cubicAugmentIndex.apply_symm_apply,raw_base,den_base,inv_one,one_mul] at hf
  funext j
  fin_cases j
  · exact hf 5
  · exact hf 9

/-- Uniform inverse function theorem near the compact set of section points,
including singular parameters. -/
theorem chart_nhds [CompleteSpace F] [CharZero F]
    (K : Set (Fin 2 → F)) (hK : IsCompact K) :
    ∃ U : Set (Axis → F), IsOpen U ∧ base '' K ⊆ U ∧ InjOn chart U := by
  have hs : IsCompact (base '' K) := by
    apply hK.image
    apply continuous_pi
    intro i
    cases i <;> simp [base] <;> fun_prop
  let D := {z : (Axis → F) × (Axis → F) | chart z.1 = chart z.2 → z.1 = z.2}
  have hi : (base '' K) ×ˢ (base '' K) ⊆ interior D := by
    rintro ⟨_,_⟩ ⟨⟨p,_,rfl⟩,⟨q,_,rfl⟩⟩
    by_cases hp : p = q
    · subst q
      obtain ⟨U,hU,hp,hj⟩ := local_chart p
      exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
        ((hU.prod hU).mem_nhds (show (base p,base p) ∈ U ×ˢ U from ⟨hp,hp⟩))
        (fun _ hz => hj hz.1 hz.2))
    · have hc (r : Fin 2 → F) : ContinuousAt chart (base r) :=
        (chart_derivative (base r) (by simp)).choose_spec.1.hasFDerivAt.continuousAt
      have hd : ContinuousAt (fun z : (Axis → F) × (Axis → F) => chart z.1 - chart z.2)
          (base p,base q) :=
        ((hc p).comp (f := Prod.fst) (x := (base p,base q)) continuousAt_fst).sub
          ((hc q).comp (f := Prod.snd) (x := (base p,base q)) continuousAt_snd)
      have he : chart (base p) - chart (base q) ≠ 0 :=
        sub_ne_zero.mpr (fun e => hp (base_injective e))
      exact mem_interior_iff_mem_nhds.mpr
        ((hd.eventually_ne he).mono (fun _ hz eq => False.elim (hz (sub_eq_zero.mpr eq))))
  obtain ⟨U,V,hU,hV,h₁,h₂,h₃⟩ := generalized_tube_lemma hs hs isOpen_interior hi
  exact ⟨U ∩ V,hU.inter hV,subset_inter h₁ h₂,fun x hx y hy =>
    (show (x,y) ∈ D from interior_subset (h₃ ⟨hx.1,hy.2⟩))⟩

def box (r : ℝ) (K : Set (Fin 2 → F)) : Set (Axis → F) :=
  {x | ‖x ∘ Sum.inl‖ ≤ r ∧ x ∘ Sum.inr ∈ K}

theorem uniform_chart [CompleteSpace F] [CharZero F] (K : Set (Fin 2 → F)) (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ (∀ t : Fin 8 → F, ‖t‖ ≤ r → (mat t).det ≠ 0) ∧
      InjOn chart (box r K) := by
  obtain ⟨U,hU,h₁,h₂⟩ := chart_nhds K hK
  let split : (Fin 8 → F) × (Fin 2 → F) → Axis → F := fun z => Sum.elim z.1 z.2
  have hc : Continuous split := by
    apply continuous_pi
    intro i
    cases i <;> simp [split] <;> fun_prop
  have hs : ({0} : Set (Fin 8 → F)) ×ˢ K ⊆ split ⁻¹' U := by
    rintro ⟨t,p⟩ ⟨ht,hp⟩
    change t = 0 at ht
    subst t
    exact h₁ ⟨p,hp,rfl⟩
  obtain ⟨V,W,hV,_,h0,hW,hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK (hU.preimage hc) hs
  have hden : ContinuousAt (fun t : Fin 8 → F => (mat t).det) 0 := by
    let j : (Fin 8 → F) → Axis → F := fun t => split (t,0)
    have hj : Continuous j := hc.comp (continuous_id.prodMk continuous_const)
    exact (den_jet (j 0)).choose_spec.1.hasFDerivAt.continuousAt.comp hj.continuousAt
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hV.mem_nhds (h0 (mem_singleton 0))) (hden.eventually_ne (y:=0) (by simp)))
  refine ⟨r,hr,fun t ht => (hr' (show t ∈ Metric.closedBall (0 : Fin 8 → F) r by
    simpa using ht)).2,h₂.mono ?_⟩
  intro x hx
  have h : (x ∘ Sum.inl,x ∘ Sum.inr) ∈ V ×ˢ W :=
    ⟨(hr' (show x ∘ Sum.inl ∈ Metric.closedBall (0 : Fin 8 → F) r by simpa using hx.1)).1,hW hx.2⟩
  have he : split (x ∘ Sum.inl,x ∘ Sum.inr) = x := by
    funext i
    cases i <;> rfl
  exact he ▸ (show split (x ∘ Sum.inl,x ∘ Sum.inr) ∈ U from hVW h)

theorem chart_eq_coordinates (x : Axis → F) (i : Axis) :
    chart x i =
    ((TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates (x (.inr 0)) (x (.inr 1)))).transform
      (mat (x ∘ Sum.inl))).coordinates (cubicAugmentIndex i) := by
  rw [CubicSiegel.transform_coordinates,TernaryCubic.coordinates_ofCoordinates]
  rfl


def top (p : Fin 2 → F) : Matrix (Fin 8) (Fin 8) F :=
  fun i j => centerD p (Pi.single (.inl j) 1) (cubicWeierstrassProjection i)

def rowPerm : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective ![0,6,1,3,5,2,4,7] (by decide)

def colPerm : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective ![0,4,1,6,7,2,3,5] (by decide)

theorem rowPerm_sign : Equiv.Perm.sign rowPerm = 1 := by
  have h : rowPerm = Equiv.swap 1 2 * Equiv.swap 1 5 * Equiv.swap 1 4 * Equiv.swap 1 6 := by decide
  rw [h]
  simp [Equiv.Perm.sign_swap']

theorem colPerm_sign : Equiv.Perm.sign colPerm = -1 := by
  have h : colPerm = Equiv.swap 1 2 * Equiv.swap 1 5 * Equiv.swap 1 7 * Equiv.swap 1 4 *
      Equiv.swap 3 6 := by decide
  rw [h]
  simp [Equiv.Perm.sign_swap']

theorem top_det (p : Fin 2 → F) : (top p).det = 36 := by
  let D := top p
  let M := D.updateRow 0 (D 0 + (-1:F) • D 6)
  let N := M.submatrix rowPerm colPerm
  have hu : N.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals
      simp [N,M,D,top,Matrix.updateRow_apply,rowPerm,colPerm,Equiv.ofBijective,
        cubicWeierstrassProjection,centerD,Pi.single_apply]
  have hd : N.det = -36 := by
    rw [Matrix.det_of_isLowerTriangular _ hu]
    norm_num [Fin.prod_univ_succ,N,M,D,top,Matrix.updateRow_apply,rowPerm,colPerm,Equiv.ofBijective,
      cubicWeierstrassProjection,centerD,Pi.single_apply]
  have he : N = (M.submatrix rowPerm id).submatrix id colPerm := rfl
  rw [he,det_permute',det_permute,rowPerm_sign,colPerm_sign,
    Matrix.det_updateRow_add_smul_self D (by decide : (0:Fin 8) ≠ 6)] at hd
  simpa [D] using hd

theorem center_det (p : Fin 2 → F) (L : (Axis → F) →L[F] (Axis → F))
    (hL : ∀ u, L u = chartDeriv (base p) u) : L.det = 36 := by
  let B : Matrix (Fin 2) (Fin 8) F :=
    fun i j => centerD p (Pi.single (.inl j) 1) (![5,9] i)
  have h : LinearMap.toMatrix' L.toLinearMap = fromBlocks (top p) 0 B 1 := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change L (Pi.single j 1) i = _
    rw [hL,chartDeriv_base,Function.comp_apply]
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change centerD p (Pi.single (.inr j) 1) (cubicWeierstrassProjection i) = 0
        fin_cases i <;> simp [centerD,cubicWeierstrassProjection,Pi.single_apply]
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change centerD p (Pi.single (.inr j) 1) (![5,9] i) = (1 : Matrix (Fin 2) (Fin 2) F) i j
        fin_cases i <;> fin_cases j <;> simp [centerD]
  change LinearMap.det L.toLinearMap = _
  rw [←LinearMap.det_toMatrix',h,det_fromBlocks_zero₁₂,det_one,top_det,mul_one]


def actionMatrix (M : Matrix (Fin 3) (Fin 3) F) : Matrix (Fin 10) (Fin 10) F :=
  M.det⁻¹ • cubicActionMatrix M

theorem actionMatrix_coord (M : Matrix (Fin 3) (Fin 3) F) (f : TernaryCubic F) :
    actionMatrix M *ᵥ f.coordinates = (f.transform M).coordinates := by
  funext i
  rw [actionMatrix,Matrix.smul_mulVec,CubicSiegel.transform_coordinates]
  rfl

theorem actionMatrix_det (M : Matrix (Fin 3) (Fin 3) F) (hM : M.det ≠ 0) :
    (actionMatrix M).det = 1 := by
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun g => (actionMatrix g).det = 1) M hM
  · intro d hd
    let v := cubicDiagonalCoeffs d (fun _ => 1)
    have he : actionMatrix (diagonal d) = (∏ i,d i)⁻¹ • diagonal v := by
      apply Matrix.ext_iff_mulVec.mpr
      intro a
      rw [←TernaryCubic.coordinates_ofCoordinates a,actionMatrix_coord,cubicDiagonal_transform,
        Matrix.smul_mulVec,TernaryCubic.coordinates_ofCoordinates]
      funext i
      simp [mulVec_diagonal,v,cubicDiagonalCoeffs]
    rw [he,Matrix.det_smul,Fintype.card_fin,det_diagonal]
    rw [det_diagonal] at hd
    have hv : ∏ i,v i = (∏ i,d i)^10 := by
      simp [v,cubicDiagonalCoeffs_formula,Fin.prod_univ_succ]
      ring
    rw [hv,←mul_pow,inv_mul_cancel₀ hd,one_pow]
  · intro t
    let j : SLChartIndex 2 := Sum.inl ⟨(t.i,t.j),t.hij⟩
    let u : Fin 8 → F := fun l => if l = cubicChartIndex j then t.c else 0
    have hj : slChart (Finset.univ (α:=SLChartIndex 2)).toList (fun l=>u (cubicChartIndex l))=t.toMatrix := by
      simp only [u,Equiv.apply_eq_iff_eq]
      rw [slChart_at_vector _ (Finset.nodup_toList _) j (Finset.mem_toList.mpr (Finset.mem_univ _))]
      rw [←slChartFactor_linear]
      rfl
    have he := cubicActionChart_det u
    rw [hj] at he
    simp [actionMatrix,he]
  · intro g h _ _ hg hh
    have he : actionMatrix (g*h) = actionMatrix h * actionMatrix g := by
      rw [actionMatrix,actionMatrix,actionMatrix,det_mul,_root_.mul_inv_rev,Matrix.smul_mul,
        Matrix.mul_smul,smul_smul,cubicActionMatrix_mul]
    rw [he,det_mul,hg,hh,mul_one]


abbrev Mat (F : Type) := Matrix (Fin 3) (Fin 3) F

def slot : Fin 8 → Fin 3 × Fin 3 :=
  ![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)]

def entry (M : Mat F) (x : Axis → F) : Mat F := mat (x ∘ Sum.inl) * M

def diagonalOne (i : Fin 8) : F := if i = 0 ∨ i = 4 then 1 else 0

def move (M : Mat F) (x : Axis → F) : Axis → F :=
  Sum.elim (fun i => (entry M x 2 2)⁻¹ * entry M x (slot i).1 (slot i).2 -
    diagonalOne i) (x ∘ Sum.inr)

def dmove (M : Mat F) (u : Axis → F) : Axis → F :=
  let H := tangent (u ∘ Sum.inl) * M
  Sum.elim (fun i => H (slot i).1 (slot i).2 - M (slot i).1 (slot i).2 * H 2 2) (u ∘ Sum.inr)

theorem move_mat (M : Mat F) (x : Axis → F) (h : entry M x 2 2 ≠ 0) :
    mat (move M x ∘ Sum.inl) = (entry M x 2 2)⁻¹ • entry M x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,tangent,move,slot,diagonalOne,inv_mul_cancel₀ h]

theorem move_base (x : Axis → F) :
    move (mat (x ∘ Sum.inl)) (base (x ∘ Sum.inr)) = x := by
  have he : entry (mat (x ∘ Sum.inl)) (base (x ∘ Sum.inr)) = mat (x ∘ Sum.inl) := by
    change mat 0 * _ = _
    rw [mat_zero,one_mul]
  funext i
  cases i with
  | inl i =>
    rw [move,he]
    fin_cases i <;> simp [mat,tangent,slot,diagonalOne,Matrix.one_apply]
  | inr i => rfl

theorem entry_jet (M : Mat F) (p : Fin 2 → F) (i j : Fin 3) :
    QuarticJet (base p) (fun x => entry M x i j)
      (fun u => (tangent (u ∘ Sum.inl) * M) i j) := by
  have hm (l : Fin 3) :
      QuarticJet (base p) (fun x => mat (x ∘ Sum.inl) i l)
        (fun u => tangent (u ∘ Sum.inl) i l) := by
    simp only [mat,Matrix.add_apply]
    have ht : QuarticJet (base p) (fun x => tangent (x ∘ Sum.inl) i l)
        (fun u => tangent (u ∘ Sum.inl) i l) := by
      fin_cases i <;> fin_cases l <;>
        first | exact QuarticJet.const (base p) 0 | exact QuarticJet.coord (base p) _
    simpa only [zero_add] using (QuarticJet.const (base p) ((1 : Mat F) i l)).add ht
  have h (l : Fin 3) : QuarticJet (base p) (fun x => mat (x ∘ Sum.inl) i l * M l j)
      (fun u => tangent (u ∘ Sum.inl) i l * M l j) := by
    apply ((hm l).mul (QuarticJet.const _ (M l j))).congr
    intro u
    rw [mul_zero,zero_add,mul_comm]
  simp only [entry,Matrix.mul_apply,Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem move_derivative (M : Mat F) (hM : M 2 2 = 1) (p : Fin 2 → F) :
    ∃ L : (Axis → F) →L[F] (Axis → F), HasStrictFDerivAt (move M) L (base p) ∧
      ∀ u, L u = dmove M u := by
  have he : entry M (base p) = M := by
    change mat 0 * _ = _
    rw [mat_zero,one_mul]
  have h (i : Axis) : QuarticJet (base p) (fun x => move M x i) (fun u => dmove M u i) := by
    cases i with
    | inr i => exact QuarticJet.coord (base p) (.inr i)
    | inl i =>
      have hp : entry M (base p) 2 2 ≠ 0 := by rw [he,hM]; exact one_ne_zero
      apply ((((entry_jet M p 2 2).inv hp).mul (entry_jet M p (slot i).1 (slot i).2)).sub
        (QuarticJet.const _ (diagonalOne i))).congr
      intro u
      simp [he,hM,dmove,sub_eq_add_neg]
  unfold QuarticJet at h
  choose L hL he using h
  exact ⟨ContinuousLinearMap.pi L,hasStrictFDerivAt_pi.mpr hL,fun u => funext fun i => he i u⟩

def action (M : Mat F) : (Axis → F) →L[F] (Axis → F) :=
  let T := (actionMatrix M).submatrix cubicAugmentIndex cubicAugmentIndex
  ⟨T.toLin',by
    change Continuous (fun z => T *ᵥ z)
    unfold Matrix.mulVec dotProduct
    fun_prop⟩

theorem action_apply (M : Mat F) (f : TernaryCubic F) :
    action M (f.coordinates ∘ cubicAugmentIndex) =
      (f.transform M).coordinates ∘ cubicAugmentIndex := by
  rw [←actionMatrix_coord]
  funext i
  exact Fintype.sum_equiv cubicAugmentIndex
    (fun j => actionMatrix M (cubicAugmentIndex i) (cubicAugmentIndex j) *
      f.coordinates (cubicAugmentIndex j))
    (fun j => actionMatrix M (cubicAugmentIndex i) j * f.coordinates j) (fun _ => rfl)

theorem action_det (M : Mat F) (hM : M.det ≠ 0) : (action M).det = 1 := by
  change LinearMap.det ((actionMatrix M).submatrix cubicAugmentIndex cubicAugmentIndex).toLin' = 1
  rw [LinearMap.det_toLin',det_submatrix_equiv_self,actionMatrix_det M hM]

theorem chart_move (M : Mat F) (x : Axis → F) (hp : entry M x 2 2 ≠ 0) :
    chart (move M x) = action M (chart x) := by
  let f := TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates (x (.inr 0)) (x (.inr 1)))
  have he : chart x = (f.transform (mat (x ∘ Sum.inl))).coordinates ∘ cubicAugmentIndex :=
    funext (chart_eq_coordinates x)
  rw [he,action_apply,TernaryCubic.transform_mul]
  funext i
  rw [chart_eq_coordinates,move_mat M x hp]
  change (f.transform ((entry M x 2 2)⁻¹ • entry M x)).coordinates _ =
    (f.transform (entry M x)).coordinates _
  have hh : (entry M x 2 2)⁻¹ • entry M x = ((entry M x 2 2)⁻¹ • (1 : Mat F)) * entry M x := by
    rw [Matrix.smul_mul,Matrix.one_mul]
  rw [hh,←TernaryCubic.transform_mul,TernaryCubic.transform_scalar _ _ (inv_ne_zero hp)]

def moveBlock : (Fin 3 ⊕ Fin 3) ⊕ Fin 2 ≃ Fin 8 :=
  Equiv.ofBijective (Sum.elim (Sum.elim ![0,1,2] ![3,4,5]) ![6,7]) (by decide)

def moveTop (M : Mat F) : Matrix (Fin 8) (Fin 8) F :=
  fun i j => dmove M (Pi.single (.inl j) 1) (.inl i)

def moveSchur (M : Mat F) : Matrix (Fin 2) (Fin 2) F :=
  fun i j => M (Fin.castSucc j) (Fin.castSucc i) - M 2 (Fin.castSucc i) * M (Fin.castSucc j) 2

theorem moveTop_det (M : Mat F) (hM : M 2 2 = 1) : (moveTop M).det = M.det^3 := by
  let D := (moveTop M).submatrix moveBlock moveBlock
  let B := D.submatrix Sum.inl Sum.inr
  have he : D = fromBlocks (fromBlocks Mᵀ 0 0 Mᵀ) B 0 (moveSchur M) := by
    ext i j
    rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
      first | rfl | (fin_cases i <;> fin_cases j)
    all_goals simp [D,moveTop,moveBlock,moveSchur,Equiv.ofBijective,dmove,slot,tangent,
      Matrix.mul_apply,Fin.sum_univ_three]
  have hS : (moveSchur M).det = M.det := by
    simp [moveSchur,Matrix.det_fin_two,Matrix.det_fin_three,hM]
    ring
  rw [←det_submatrix_equiv_self moveBlock (moveTop M)]
  change D.det = _
  rw [he,det_fromBlocks_zero₂₁,
    det_fromBlocks_zero₂₁,det_transpose,hS]
  ring

theorem move_det (M : Mat F) (hM : M 2 2 = 1) (L : (Axis → F) →L[F] (Axis → F))
    (hL : ∀ u, L u = dmove M u) : L.det = M.det^3 := by
  let B := (LinearMap.toMatrix' L.toLinearMap).submatrix Sum.inl Sum.inr
  have h : LinearMap.toMatrix' L.toLinearMap = fromBlocks (moveTop M) B 0 1 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inr j => rfl
      | inl j =>
        rw [LinearMap.toMatrix'_apply]
        exact congrFun (hL _) (.inl i)
    | inr i =>
      rw [LinearMap.toMatrix'_apply]
      change L (Pi.single j 1) (.inr i) = _
      rw [hL]
      cases j with
      | inl j => simp [dmove]
      | inr j => simp [dmove,Pi.single_apply,Matrix.one_apply]
  change LinearMap.det L.toLinearMap = _
  rw [←LinearMap.det_toMatrix',h,det_fromBlocks_zero₂₁,moveTop_det M hM,det_one,mul_one]

/-- The determinant of the full ten-dimensional chart. Right multiplication
on the normalized projective coordinates contributes the third power of
the determinant, while the coefficient action has determinant one. -/
theorem chart_jacobian (x : Axis → F) (hd : den x ≠ 0) :
    ∃ L : (Axis → F) →L[F] (Axis → F), HasStrictFDerivAt chart L x ∧
      L.det = 36 * (den x)⁻¹ ^ 3 := by
  let p := x ∘ Sum.inr
  let M := mat (x ∘ Sum.inl)
  have hm : M 2 2 = 1 := by simp [M,mat,tangent]
  have he : entry M (base p) = M := by
    change mat 0 * _ = _
    rw [mat_zero,one_mul]
  have hc : chart ∘ move M =ᶠ[𝓝 (base p)] action M ∘ chart := by
    have hp : ContinuousAt (fun y => entry M y 2 2) (base p) :=
      (entry_jet M p 2 2).choose_spec.1.hasFDerivAt.continuousAt
    exact (hp.eventually_ne (y:=0) (by rw [he,hm]; exact one_ne_zero)).mono
      (fun y hy => chart_move M y hy)
  obtain ⟨L,hL,_⟩ := chart_derivative x hd
  obtain ⟨U,hU,hu⟩ := move_derivative M hm p
  obtain ⟨V,hV,hv⟩ := chart_derivative (base p) (by simp)
  have hL' : HasStrictFDerivAt chart L (move M (base p)) := by
    rw [show move M (base p) = x from move_base x]
    exact hL
  have h₁ := hL'.hasFDerivAt.comp (base p) hU.hasFDerivAt
  have h₂ := (((action M).hasFDerivAt).comp (base p) hV.hasFDerivAt).congr_of_eventuallyEq hc
  have ha : (L.comp U).det = ((action M).comp V).det := congrArg ContinuousLinearMap.det (h₁.unique h₂)
  have hh : L.det * den x ^ 3 = 36 := by
    change LinearMap.det (L.toLinearMap.comp U.toLinearMap) =
      LinearMap.det ((action M).toLinearMap.comp V.toLinearMap) at ha
    rw [LinearMap.det_comp,LinearMap.det_comp] at ha
    change L.det * U.det = (action M).det * V.det at ha
    rw [move_det M hm U hu,action_det M hd,one_mul,center_det p V hv] at ha
    exact ha
  refine ⟨L,hL,?_⟩
  rw [←hh,mul_assoc,←mul_pow,mul_inv_cancel₀ hd,one_pow,mul_one]


def dilation (c : F) : (Axis → F) →L[F] (Axis → F) :=
  let T : Matrix Axis Axis F :=
    diagonal (Sum.elim (fun _ => 1) ![(c^4)⁻¹,(c^6)⁻¹])
  ⟨T.toLin',by
    change Continuous (fun z => T *ᵥ z)
    unfold Matrix.mulVec dotProduct
    fun_prop⟩

theorem dilation_apply (c : F) (x : Axis → F) (i : Axis) :
    dilation c x i = Sum.elim (fun _ => 1) ![(c^4)⁻¹,(c^6)⁻¹] i * x i := by
  exact mulVec_diagonal (Sum.elim (fun _ : Fin 8 => 1) ![(c^4)⁻¹,(c^6)⁻¹]) x i

theorem dilation_det (c : F) : (dilation c).det = (c^10)⁻¹ := by
  change LinearMap.det (diagonal (Sum.elim (fun _ : Fin 8 => 1) ![(c^4)⁻¹,(c^6)⁻¹])).toLin' = _
  rw [LinearMap.det_toLin',det_diagonal,Fintype.prod_sum_type,Fin.prod_univ_two]
  simp [←mul_inv,←pow_add]

theorem dilation_group (c : F) (x : Axis → F) : dilation c x ∘ Sum.inl = x ∘ Sum.inl := by
  funext i
  simp [dilation_apply]

def scaled (c : F) (H : Mat F) (x : Axis → F) := (c • action H) (chart (dilation c x))

theorem output_det (c : F) (H : Mat F) (hH : H.det ≠ 0) :
    (c • action H).det = c^10 := by
  change LinearMap.det (c • (action H).toLinearMap) = _
  rw [LinearMap.det_smul]
  change _ * (action H).det = _
  rw [action_det H hH,mul_one,Module.finrank_pi]
  rfl

/-- The output dilation has determinant c^10. Normalizing A and B
contributes its reciprocal, leaving the same density for all translations
and nonzero scales. -/
theorem scaled_jacobian (c : F) (hc : c ≠ 0) (H : Mat F) (hH : H.det ≠ 0)
    (x : Axis → F) (hx : den x ≠ 0) :
    ∃ L : (Axis → F) →L[F] (Axis → F), HasStrictFDerivAt (scaled c H) L x ∧
      L.det = 36 * (den x)⁻¹ ^ 3 := by
  have he : den (dilation c x) = den x := by rw [den,dilation_group]; rfl
  obtain ⟨L,hL,h⟩ := chart_jacobian (dilation c x) (he.trans_ne hx)
  rw [he] at h
  let U := c • action H
  refine ⟨U.comp (L.comp (dilation c)), U.hasStrictFDerivAt.comp x
    (hL.comp x (dilation c).hasStrictFDerivAt),?_⟩
  change LinearMap.det (U.toLinearMap.comp (L.toLinearMap.comp (dilation c).toLinearMap)) = _
  rw [LinearMap.det_comp,LinearMap.det_comp]
  change (c • action H).det * (L.det * (dilation c).det) = _
  rw [h,output_det c H hH,dilation_det,mul_left_comm,mul_inv_cancel₀ (pow_ne_zero _ hc),mul_one]

theorem injective_det (A : (Axis → F) →L[F] (Axis → F)) (h : A.det ≠ 0) :
    Function.Injective A := by
  have hd : IsUnit (LinearMap.det A.toLinearMap) := isUnit_iff_ne_zero.mpr h
  intro x y hxy
  apply (LinearMap.equivOfIsUnitDet hd).injective
  rw [LinearMap.equivOfIsUnitDet_apply,LinearMap.equivOfIsUnitDet_apply]
  exact hxy

theorem scaled_injective (c : F) (hc : c ≠ 0) (H : Mat F) (hH : H.det ≠ 0)
    (r : ℝ) (K : Set (Fin 2 → F)) (hi : InjOn chart (box r K)) :
    InjOn (scaled c H) (dilation c ⁻¹' box r K) := by
  have hf := injective_det (c • action H) ((output_det c H hH).trans_ne (pow_ne_zero _ hc))
  have hg := injective_det (dilation c) ((dilation_det c).trans_ne (inv_ne_zero (pow_ne_zero _ hc)))
  exact fun _ hx _ hy he => hg (hi hx hy (hf he))


open MeasureTheory
open scoped ENNReal

def coeffs (x : Axis → F) := x ∘ cubicAugmentIndex.symm

def density (d : ℕ) (t : Fin 8 → F) : ℝ≥0∞ :=
  ENNReal.ofReal (‖(36:F) * (mat t).det⁻¹ ^ 3‖ ^ d)

def rectangle (W : Set (Fin 8 → F)) (S : Set (Fin 2 → F)) : Set (Axis → F) :=
  {x | x ∘ Sum.inl ∈ W ∧ x ∘ Sum.inr ∈ S}

def region (c : F) (H : Mat F) (W : Set (Fin 8 → F)) (S : Set (Fin 2 → F)) : Set (Fin 10 → F) :=
  coeffs '' (scaled c H '' rectangle W S)

def scaleMatrix (c : F) : Mat F := diagonal ![c^2,c^3,1]

theorem scaleMatrix_det (c : F) (hc : c ≠ 0) : (scaleMatrix c).det ≠ 0 := by
  simp [scaleMatrix,Matrix.det_diagonal,Fin.prod_univ_three,hc]

def model (p : Fin 2 → F) := TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates (p 0) (p 1))

theorem scaled_model (c : F) (hc : c ≠ 0) (p : Fin 2 → F) :
    ((model p).transform (scaleMatrix c)).coordinates =
      c • cubicWeierstrassCoordinates ((c^4)⁻¹ * p 0) ((c^6)⁻¹ * p 1) := by
  rw [scaleMatrix,cubicDiagonal_transform,model,TernaryCubic.coordinates_ofCoordinates]
  funext i
  fin_cases i <;> simp [cubicDiagonalCoeffs_formula,cubicWeierstrassCoordinates,Fin.prod_univ_three]
    <;> field_simp

theorem scaled_coordinates (c : F) (hc : c ≠ 0) (H : Mat F) (x : Axis → F) :
    coeffs (scaled c H x) =
      ((((model (x ∘ Sum.inr)).transform (scaleMatrix c)).transform (mat (x ∘ Sum.inl))).transform
        H).coordinates := by
  let f := model (dilation c x ∘ Sum.inr)
  have h : chart (dilation c x) =
      (f.transform (mat (x ∘ Sum.inl))).coordinates ∘ cubicAugmentIndex := by
    funext i
    rw [chart_eq_coordinates,dilation_group]
    rfl
  have he : ((model (x ∘ Sum.inr)).transform (scaleMatrix c)).coordinates = c • f.coordinates := by
    rw [scaled_model c hc]
    simp [f,model,dilation_apply,TernaryCubic.coordinates_ofCoordinates]
  rw [scaled,h,_root_.smul_apply,action_apply]
  conv_rhs =>
    rw [←actionMatrix_coord,←actionMatrix_coord,he,Matrix.mulVec_smul,Matrix.mulVec_smul,
      actionMatrix_coord,actionMatrix_coord]
  funext i
  simp [coeffs]

def pair (z : Fin 10 → F) : Fin 2 → F :=
  ![ternaryCubicExplicitInvariantPair.evalA z / 6^4,ternaryCubicExplicitInvariantPair.evalB z / 6^6]

theorem pair_continuous : Continuous (pair (F:=F)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (MvPolynomial.continuous_eval _).div_const _
  · exact (MvPolynomial.continuous_eval _).div_const _

variable {K : Type} [Field K] [NumberField K]
open scoped NumberField

theorem pair_model [CharZero F] (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (p : Fin 2 → F) (G : Mat F) (hg : G.det ≠ 0) :
    pair (((model p).transform G).coordinates) = p := by
  obtain ⟨ha,hb⟩ := ternaryCubicTransform_invariants v hInv (model p) G hg
  have he : (model p).coordinates = cubicWeierstrassCoordinates (p 0) (p 1) :=
    TernaryCubic.coordinates_ofCoordinates _
  rw [he,(cubicSection_invariant_values _ _).1] at ha
  rw [he,(cubicSection_invariant_values _ _).2] at hb
  funext i
  fin_cases i
  · change ternaryCubicExplicitInvariantPair.evalA ((model p).transform G).coordinates / 6^4 = p 0
    rw [ha]
    field_simp
    ring
  · change ternaryCubicExplicitInvariantPair.evalB ((model p).transform G).coordinates / 6^6 = p 1
    rw [hb]
    field_simp
    ring

theorem pair_scaled [CharZero F] (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (c : F) (hc : c ≠ 0) (H : Mat F) (hH : H.det ≠ 0) (x : Axis → F) (hd : den x ≠ 0) :
    pair (coeffs (scaled c H x)) = x ∘ Sum.inr := by
  let G := scaleMatrix c * (mat (x ∘ Sum.inl) * H)
  have hg : G.det ≠ 0 := by
    unfold G
    rw [Matrix.det_mul,Matrix.det_mul]
    exact mul_ne_zero (scaleMatrix_det c hc) (mul_ne_zero hd hH)
  rw [scaled_coordinates c hc,TernaryCubic.transform_mul,TernaryCubic.transform_mul]
  exact pair_model v hInv _ G hg

theorem mat_continuous : Continuous (mat (R:=F)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [mat,tangent] <;> fun_prop

open CubicPoint MulOpposite
open scoped MatrixGroups Matrix.Norms.Elementwise

def parameters (d : ℝ) : Set (Fin 8 → F) := {t | ∃ N, cubicWindowPair d (mat t) N}

def matrixCoords (M : Mat F) (i : Fin 8) :=
  M (slot i).1 (slot i).2 - (1 : Matrix (Fin 3) (Fin 3) F) (slot i).1 (slot i).2

theorem mat_matrixCoords (M : Mat F) (h : M 2 2 = 1) :
    mat (matrixCoords M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,tangent,matrixCoords,slot,Matrix.one_apply,h]

theorem matrixCoords_mat (t : Fin 8 → F) : matrixCoords (mat t) = t := by
  funext i
  fin_cases i <;> simp [mat,tangent,matrixCoords,slot,Matrix.one_apply]

theorem matrixCoords_continuous : Continuous (matrixCoords (F:=F)) := by
  unfold matrixCoords
  fun_prop

theorem matrixCoords_norm {d : ℝ} {M : Mat F} (h : cubicWindowBox d M) :
    ‖matrixCoords M‖ ≤ d := by
  have h0 := (norm_nonneg _).trans (h.2 0 0)
  exact (pi_norm_le_iff_of_nonneg h0).mpr (fun i => h.2 _ _)

theorem parameters_norm {d : ℝ} {t : Fin 8 → F} (ht : t ∈ parameters d) : ‖t‖ ≤ d := by
  obtain ⟨_,h⟩ := ht
  simpa only [matrixCoords_mat] using matrixCoords_norm h.1

theorem parameters_compact [ProperSpace F] (d : ℝ) :
    IsCompact (parameters (F:=F) d) := by
  let U := {x : Mat F × Mat F | cubicWindowPair d x.1 x.2}
  have hU : IsCompact U := by
    have hC : IsCompact ({M : Mat F | cubicWindowBox d M} ×ˢ {N : Mat F | cubicWindowBox d N}) :=
      (cubicWindowBox_compact d).prod (cubicWindowBox_compact d)
    let V := {x : Mat F × Mat F | x.1*x.2 = (x.1*x.2) 2 2 • (1 : Mat F) ∧
      x.2*x.1 = (x.2*x.1) 2 2 • (1 : Mat F)}
    have hV : IsClosed V := by
      have h (f : Mat F × Mat F → Mat F) (hf : Continuous f) :
          IsClosed {x | f x = (f x) 2 2 • (1 : Mat F)} :=
        isClosed_eq hf (((continuous_apply 2).comp ((continuous_apply 2).comp hf)).smul continuous_const)
      exact (h _ (continuous_fst.mul continuous_snd)).inter (h _ (continuous_snd.mul continuous_fst))
    have he : U = ({M : Mat F | cubicWindowBox d M} ×ˢ {N : Mat F | cubicWindowBox d N}) ∩ V := by
      ext x
      exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
    rw [he]
    exact hC.inter_right hV
  have he : parameters (F:=F) d = (matrixCoords ∘ Prod.fst) '' U := by
    ext t
    constructor
    · rintro ⟨N,hN⟩
      exact ⟨(mat t,N),hN,matrixCoords_mat t⟩
    · rintro ⟨⟨M,N⟩,h,rfl⟩
      refine ⟨N,?_⟩
      change cubicWindowPair d (mat (matrixCoords M)) N
      rw [mat_matrixCoords M h.1.1]
      exact h
  rw [he]
  exact hU.image (matrixCoords_continuous.comp continuous_fst)

theorem parameters_nhds (d : ℝ) (hd : 0 < d) :
    parameters (F:=F) d ∈ 𝓝 0 := by
  let a (t : Fin 8 → F) := (mat t).adjugate 2 2
  let n (t : Fin 8 → F) := (a t)⁻¹ • (mat t).adjugate
  have ha : Continuous a :=
    (continuous_apply 2).comp ((continuous_apply 2).comp mat_continuous.matrix_adjugate)
  have h0 : a 0 = 1 := by simp [a]
  have hn : ContinuousAt n 0 :=
    (ha.continuousAt.inv₀ (h0 ▸ one_ne_zero)).smul mat_continuous.matrix_adjugate.continuousAt
  have hn0 : n 0 = 1 := by simp [n,h0]
  have hm := (mat_continuous (F:=F)).continuousAt (x:=0) (Metric.ball_mem_nhds _ hd)
  have ht := hn (Metric.ball_mem_nhds _ hd)
  rw [mat_zero] at hm
  rw [hn0] at ht
  filter_upwards [hm,ht,ha.continuousAt.eventually_ne (h0 ▸ one_ne_zero)] with t hm ht ha
  change mat t ∈ Metric.ball 1 d at hm
  change n t ∈ Metric.ball 1 d at ht
  rw [Metric.mem_ball,dist_eq_norm] at hm ht
  refine ⟨n t,⟨by simp [mat,tangent],(Matrix.norm_le_iff hd.le).mp hm.le⟩,
    ⟨inv_mul_cancel₀ ha,(Matrix.norm_le_iff hd.le).mp ht.le⟩,?_,?_⟩
  · simp [n,Matrix.mul_adjugate,smul_smul]
  · simp [n,Matrix.adjugate_mul,smul_smul]

def shellRepresentative (c : F) (p : Fin 2 → F) := (model p).transform (scaleMatrix c)

theorem shellRepresentative_eq (c : F) (hc : c ≠ 0) (p : Fin 2 → F) :
    shellRepresentative c p = TernaryCubic.ofCoordinates (fun i => c *
      cubicWeierstrassCoordinates (p 0 / c^4) (p 1 / c^6) i) := by
  apply Function.LeftInverse.injective TernaryCubic.ofCoordinates_coordinates
  rw [shellRepresentative,scaled_model c hc,TernaryCubic.coordinates_ofCoordinates]
  simp only [div_eq_inv_mul]
  rfl

theorem window_coordinates {d : ℝ} {g : (PGL(Fin 3,F))ᵐᵒᵖ}
    (hg : g ∈ cubicWindowPlace F d) :
    ∃ t ∈ parameters d, ∃ G : GL (Fin 3) F, G.val = mat t ∧ g = op (ProjGenLinGroup.mk G) := by
  obtain ⟨G,H,h,rfl⟩ := hg
  have he := mat_matrixCoords G.val h.1.1
  exact ⟨matrixCoords G.val,⟨H.val,by rw [he]; exact h⟩,G,he.symm,rfl⟩

theorem region_window_iff (d : ℝ) (hd : ∀ M : Mat F, cubicWindowBox d M → M.det ≠ 0)
    (c : F) (hc : c ≠ 0) (H : Mat F) (S : Set (Fin 2 → F)) (z : Fin 10 → F) :
    z ∈ region c H (parameters d) S ↔
      ∃ p ∈ S, ∃ g ∈ cubicWindowPlace F d,
        ((CubicSiegel.act g (shellRepresentative c p)).transform H).coordinates = z := by
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨N,hN⟩ := hx.1
    let G := GeneralLinearGroup.mkOfDetNeZero _ (hd _ hN.1)
    let J := GeneralLinearGroup.mkOfDetNeZero _ (hd _ hN.2.1)
    refine ⟨x ∘ Sum.inr,hx.2,op (ProjGenLinGroup.mk G),⟨G,J,hN,rfl⟩,?_⟩
    rw [CubicSiegel.act_mk,scaled_coordinates c hc]
    rfl
  · rintro ⟨p,hp,g,hg,rfl⟩
    obtain ⟨t,ht,G,hG,rfl⟩ := window_coordinates hg
    let x : Axis → F := Sum.elim t p
    refine ⟨_,⟨x,⟨ht,hp⟩,rfl⟩,?_⟩
    rw [CubicSiegel.act_mk,hG,scaled_coordinates c hc]
    rfl

theorem window_injective (d : ℝ) (c : F) (hc : c ≠ 0) (H : Mat F) (S : Set (Fin 2 → F))
    (hi : InjOn (scaled c H) (rectangle (parameters d) S)) {p : Fin 2 → F} (hp : p ∈ S) :
    InjOn (fun g => CubicSiegel.act g (shellRepresentative c p)) (cubicWindowPlace F d) := by
  intro g hg h hh he
  obtain ⟨t,ht,G,hG,rfl⟩ := window_coordinates hg
  obtain ⟨u,hu,U,hU,rfl⟩ := window_coordinates hh
  dsimp only at he
  rw [CubicSiegel.act_mk,CubicSiegel.act_mk,hG,hU] at he
  let x : Axis → F := Sum.elim t p
  let y : Axis → F := Sum.elim u p
  have hxy : coeffs (scaled c H x) = coeffs (scaled c H y) := by
    rw [scaled_coordinates c hc,scaled_coordinates c hc]
    exact congrArg (fun f : TernaryCubic F => (f.transform H).coordinates) he
  have h' : x = y := by
    apply hi (show x ∈ rectangle _ _ from ⟨ht,hp⟩) (show y ∈ rectangle _ _ from ⟨hu,hp⟩)
    funext i
    simpa [coeffs] using congrFun hxy (cubicAugmentIndex i)
  have htu : t = u := funext fun i => congrFun h' (.inl i)
  rw [show G = U from Units.ext (by rw [hG,hU,htu])]

/-- Shrinking the symmetric window once suffices for all translated
and scaled sections whose normalized invariants lie in the same compact set. -/
theorem uniform_window [CompleteSpace F] [CharZero F] (T : Set (Fin 2 → F)) (hT : IsCompact T) :
    ∃ r : ℝ, 0 < r ∧ ∀ d : ℝ, d ≤ r →
      (∀ M : Mat F, cubicWindowBox d M → M.det ≠ 0) ∧
      ∀ c : F, c ≠ 0 → ∀ H : Mat F, H.det ≠ 0 → ∀ S : Set (Fin 2 → F),
      (∀ p ∈ S, (![(c^4)⁻¹ * p 0,(c^6)⁻¹ * p 1] : Fin 2 → F) ∈ T) →
      InjOn (scaled c H) (rectangle (parameters d) S) := by
  obtain ⟨r,hr,hd,hi⟩ := uniform_chart T hT
  refine ⟨r,hr,fun d hdr => ⟨?_,?_⟩⟩
  · intro M hM
    have h := hd (matrixCoords M) ((matrixCoords_norm hM).trans hdr)
    rwa [mat_matrixCoords M hM.1] at h
  · intro c hc H hH S hS
    apply (scaled_injective c hc H hH r T hi).mono
    intro x hx
    constructor
    · rw [dilation_group]
      exact (parameters_norm hx.1).trans hdr
    · have he : dilation c x ∘ Sum.inr = ![(c^4)⁻¹ * x (.inr 0),(c^6)⁻¹ * x (.inr 1)] := by
        funext i
        fin_cases i <;> simp [dilation_apply]
      rw [he]
      exact hS _ hx.2

variable [MeasurableSpace F] [BorelSpace F] [ProperSpace F]
open QuarticArchChart (vector)

def axes (μ : Measure F) := Measure.pi (fun _ : Axis => μ)

def factor (μ : Measure F) (d : ℕ) (W : Set (Fin 8 → F)) :=
  ∫⁻ t in W, density d t ∂vector μ 8

variable (μ : Measure F) [μ.IsAddHaarMeasure]

instance axes_isAddHaar : (axes μ).IsAddHaarMeasure := by
  unfold axes
  infer_instance

omit [BorelSpace F] in
theorem coeffs_mass (T : Set (Axis → F)) : vector μ 10 (coeffs '' T) = axes μ T := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 10 => F) cubicAugmentIndex
  have he : MeasurePreserving e (axes μ) (vector μ 10) :=
    measurePreserving_piCongrLeft (fun _ : Fin 10 => μ) cubicAugmentIndex
  have hf : coeffs = e := by
    funext x i
    obtain ⟨j,rfl⟩ := cubicAugmentIndex.surjective i
    simp [coeffs,e,MeasurableEquiv.piCongrLeft_apply_apply]
  rw [hf,←he.measure_preimage_emb e.measurableEmbedding,Set.preimage_image_eq _ e.injective]

theorem density_measurable (d : ℕ) : Measurable (density (F:=F) d) := by
  have hm : Measurable (fun t : Fin 8 → F => (mat t).det) := mat_continuous.matrix_det.measurable
  unfold density
  fun_prop

omit [NontriviallyNormedField F] [BorelSpace F] [ProperSpace F] in
theorem rectangle_measurable {W : Set (Fin 8 → F)} {S : Set (Fin 2 → F)}
    (hw : MeasurableSet W) (hs : MeasurableSet S) : MeasurableSet (rectangle W S) :=
  (hw.prod hs).preimage (MeasurableEquiv.sumPiEquivProdPi (fun _ : Axis => F)).measurable

theorem rectangle_integral (d : ℕ) {W : Set (Fin 8 → F)} {S : Set (Fin 2 → F)}
    (hw : MeasurableSet W) (hs : MeasurableSet S) :
    (∫⁻ x in rectangle W S, density d (x ∘ Sum.inl) ∂axes μ) = factor μ d W * vector μ 2 S := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Axis => F)
  have he : MeasurePreserving e (axes μ) ((vector μ 8).prod (vector μ 2)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : Axis => μ)
  let J (z : (Fin 8 → F) × (Fin 2 → F)) := density d z.1
  have hJ : Measurable J := (density_measurable d).comp measurable_fst
  have h := setLIntegral_map (μ:=axes μ) (hw.prod hs) hJ he.measurable
  rw [he.map_eq,←Measure.prod_restrict] at h
  change (∫⁻ z,J z ∂((vector μ 8).restrict W).prod ((vector μ 2).restrict S)) =
    (∫⁻ x in rectangle W S,density d (x ∘ Sum.inl) ∂axes μ) at h
  rw [←h]
  simpa [J,factor] using (lintegral_prod_mul
    (μ:=(vector μ 8).restrict W) (ν:=(vector μ 2).restrict S)
    (density_measurable d).aemeasurable
    (measurable_const (a:= (1 : ℝ≥0∞))).aemeasurable)

theorem parameters_factor [CharZero F] (d : ℝ) (hd : 0 < d)
    (hM : ∀ M : Mat F, cubicWindowBox d M → M.det ≠ 0) (e : ℕ) :
    factor μ e (parameters d) ≠ 0 ∧ factor μ e (parameters d) ≠ ⊤ := by
  have hW := parameters_compact (F:=F) d
  have ht (t : Fin 8 → F) (h : t ∈ parameters d) : (mat t).det ≠ 0 := hM _ h.choose_spec.1
  constructor
  · apply ne_of_gt
    rw [factor,setLIntegral_pos_iff (density_measurable e)]
    have hs : parameters d ⊆ Function.support (density (F:=F) e) := by
      intro t h
      have hp : (36:F) * (mat t).det⁻¹ ^ 3 ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero _ (inv_ne_zero (ht _ h)))
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr hp) _))
    rw [Set.inter_eq_self_of_subset_right hs]
    exact Measure.measure_pos_of_mem_nhds _ (parameters_nhds d hd)
  · let f := fun t : Fin 8 → F => ‖(36:F) * (mat t).det⁻¹ ^ 3‖ ^ e
    have hf : ContinuousOn f (parameters d) :=
      (continuousOn_const.mul ((mat_continuous.matrix_det.continuousOn.inv₀ ht).pow 3)).norm.pow e
    obtain ⟨B,hB⟩ := (hW.image_of_continuousOn hf).bddAbove
    apply ne_of_lt
    apply setLIntegral_lt_top_of_le_nnreal hW.measure_lt_top.ne
    refine ⟨B.toNNReal,fun t h => ?_⟩
    exact ENNReal.ofReal_le_ofReal (hB (mem_image_of_mem f h))

omit [μ.IsAddHaarMeasure] in
theorem projection_of_mass [CharZero F] (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (d : ℕ) (c : F) (hc : c ≠ 0) (H : Mat F) (hH : H.det ≠ 0)
    {W : Set (Fin 8 → F)} {S : Set (Fin 2 → F)}
    (hs : MeasurableSet S) (hd : ∀ t ∈ W, (mat t).det ≠ 0)
    (hm : ∀ A : Set (Fin 2 → F), MeasurableSet A → A ⊆ S →
      vector μ 10 (region c H W A) = factor μ d W * vector μ 2 A) :
    Measure.map pair ((vector μ 10).restrict (region c H W S)) =
      factor μ d W • (vector μ 2).restrict S := by
  ext A hA
  have hp := pair_continuous (F:=F) |>.measurable
  have h : pair ⁻¹' A ∩ region c H W S = region c H W (A ∩ S) := by
    ext z
    constructor
    · rintro ⟨hz,_,⟨x,hx,rfl⟩,rfl⟩
      rw [Set.mem_preimage,pair_scaled v hInv c hc H hH x (hd _ hx.1)] at hz
      exact ⟨_,⟨x,⟨hx.1,hz,hx.2⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨by rw [Set.mem_preimage,pair_scaled v hInv c hc H hH x (hd _ hx.1)]; exact hx.2.1,
        _,⟨x,⟨hx.1,hx.2.2⟩,rfl⟩,rfl⟩
  rw [Measure.map_apply hp hA,Measure.restrict_apply (hA.preimage hp),h,
    hm _ (hA.inter hs) Set.inter_subset_right,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hA]

variable [NormedAlgebra ℝ F] [FiniteDimensional ℝ F]

theorem region_mass (d : ℕ) (c : F) (H : Mat F) {W : Set (Fin 8 → F)} {S : Set (Fin 2 → F)}
    (hw : MeasurableSet W) (hs : MeasurableSet S) (hi : InjOn (scaled c H) (rectangle W S))
    (hj : ∀ x ∈ rectangle W S, ∃ L : (Axis → F) →L[ℝ] (Axis → F), HasFDerivAt (scaled c H) L x ∧
      ENNReal.ofReal |L.det| = density d (x ∘ Sum.inl)) :
    MeasurableSet (region c H W S) ∧ vector μ 10 (region c H W S) = factor μ d W * vector μ 2 S := by
  have hm := rectangle_measurable hw hs
  have ht : ContinuousOn (scaled c H) (rectangle W S) :=
    fun x hx => (hj x hx).choose_spec.1.continuousAt.continuousWithinAt
  constructor
  · apply (hm.image_of_continuousOn_injOn ht hi).image_of_continuousOn_injOn
    · unfold coeffs
      fun_prop
    · intro x _ y _ hxy
      exact funext fun i => by simpa [coeffs] using congrFun hxy (cubicAugmentIndex i)
  · rw [region,coeffs_mass,QuarticArchChart.mass_of_jacobian _ hm hi
      (fun x => density d (x ∘ Sum.inl)) hj,rectangle_integral μ d hw hs]

theorem real_mass (ν : Measure ℝ) [ν.IsAddHaarMeasure] (c : ℝ) (hc : c ≠ 0)
    (H : Mat ℝ) (hH : H.det ≠ 0) {W : Set (Fin 8 → ℝ)} {S : Set (Fin 2 → ℝ)}
    (hw : MeasurableSet W) (hs : MeasurableSet S) (hd : ∀ t ∈ W, (mat t).det ≠ 0)
    (hi : InjOn (scaled c H) (rectangle W S)) :
    MeasurableSet (region c H W S) ∧ vector ν 10 (region c H W S) = factor ν 1 W * vector ν 2 S := by
  apply region_mass ν 1 c H hw hs hi
  intro x hx
  obtain ⟨L,hL,he⟩ := scaled_jacobian c hc H hH x (hd _ hx.1)
  exact ⟨L,hL.hasFDerivAt,by simp [he,density,den,Real.norm_eq_abs]⟩

theorem complex_mass (ν : Measure ℂ) [ν.IsAddHaarMeasure] (c : ℂ) (hc : c ≠ 0)
    (H : Mat ℂ) (hH : H.det ≠ 0) {W : Set (Fin 8 → ℂ)} {S : Set (Fin 2 → ℂ)}
    (hw : MeasurableSet W) (hs : MeasurableSet S) (hd : ∀ t ∈ W, (mat t).det ≠ 0)
    (hi : InjOn (scaled c H) (rectangle W S)) :
    MeasurableSet (region c H W S) ∧ vector ν 10 (region c H W S) = factor ν 2 W * vector ν 2 S := by
  apply region_mass ν 2 c H hw hs hi
  intro x hx
  obtain ⟨L,hL,he⟩ := scaled_jacobian c hc H hH x (hd _ hx.1)
  refine ⟨L.restrictScalars ℝ,hL.hasFDerivAt.restrictScalars ℝ,?_⟩
  rw [complexContinuousLinearMap_realDet,abs_of_nonneg (sq_nonneg _),he]
  rfl

theorem real_projection (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (ν : Measure ℝ) [ν.IsAddHaarMeasure] (d : ℝ)
    (hd : ∀ M : Mat ℝ, cubicWindowBox d M → M.det ≠ 0)
    (c : ℝ) (hc : c ≠ 0) (H : Mat ℝ) (hH : H.det ≠ 0)
    {S : Set (Fin 2 → ℝ)} (hs : MeasurableSet S)
    (hi : InjOn (scaled c H) (rectangle (parameters d) S)) :
    MeasurableSet (region c H (parameters d) S) ∧
      Measure.map pair ((vector ν 10).restrict (region c H (parameters d) S)) =
        factor ν 1 (parameters d) • (vector ν 2).restrict S := by
  have hw := (parameters_compact (F:=ℝ) d).isClosed.measurableSet
  have hw' : ∀ t ∈ parameters (F:=ℝ) d, (mat t).det ≠ 0 := fun _ ht => hd _ ht.choose_spec.1
  refine ⟨(real_mass ν c hc H hH hw hs hw' hi).1,projection_of_mass ν v hInv _ c hc H hH hs hw' ?_⟩
  intro A hA hAS
  have hiA : InjOn (scaled c H) (rectangle (parameters d) A) := by
    apply hi.mono
    intro x hx
    exact ⟨hx.1,hAS hx.2⟩
  exact (real_mass ν c hc H hH hw hA hw' hiA).2

theorem complex_projection (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (ν : Measure ℂ) [ν.IsAddHaarMeasure] (d : ℝ)
    (hd : ∀ M : Mat ℂ, cubicWindowBox d M → M.det ≠ 0)
    (c : ℂ) (hc : c ≠ 0) (H : Mat ℂ) (hH : H.det ≠ 0)
    {S : Set (Fin 2 → ℂ)} (hs : MeasurableSet S)
    (hi : InjOn (scaled c H) (rectangle (parameters d) S)) :
    MeasurableSet (region c H (parameters d) S) ∧
      Measure.map pair ((vector ν 10).restrict (region c H (parameters d) S)) =
        factor ν 2 (parameters d) • (vector ν 2).restrict S := by
  have hw := (parameters_compact (F:=ℂ) d).isClosed.measurableSet
  have hw' : ∀ t ∈ parameters (F:=ℂ) d, (mat t).det ≠ 0 := fun _ ht => hd _ ht.choose_spec.1
  refine ⟨(complex_mass ν c hc H hH hw hs hw' hi).1,projection_of_mass ν v hInv _ c hc H hH hs hw' ?_⟩
  intro A hA hAS
  have hiA : InjOn (scaled c H) (rectangle (parameters d) A) := by
    apply hi.mono
    intro x hx
    exact ⟨hx.1,hAS hx.2⟩
  exact (complex_mass ν c hc H hH hw hA hw' hiA).2

end SelmerRank.CubicArchVolume
