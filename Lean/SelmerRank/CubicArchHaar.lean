import SelmerRank.CubicFiniteProduct
import SelmerRank.CubicShellAggregate
import SelmerRank.QuarticArchHaarNormalization
import SelmerRank.QuarticWeilArch
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
The eight projective coordinates in the cubic window are normalized by the
last diagonal entry. Right multiplication in these coordinates preserves
the gauge |det M|⁻³ and gives left Haar measure on the opposite group.
This identifies the archimedean factor in ar193 and ar194 independently
of the chosen regular window.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter MulOpposite NumberField NumberField.InfinitePlace
open scoped Classical ENNReal MatrixGroups Topology NumberField BigOperators

namespace SelmerRank.CubicArchHaar
open CubicArchVolume CubicPoint

section
variable {F : Type} [NontriviallyNormedField F]

def den (x : Fin 8 → F) := (mat x).det

def pivot (G : Mat F) (x : Fin 8 → F) := (mat x * G) 2 2

def right (G : Mat F) (x : Fin 8 → F) (i : Fin 8) :=
  (pivot G x)⁻¹ * (mat x * G) (slot i).1 (slot i).2 - diagonalOne i

theorem mat_inj : Function.Injective (mat (R:=F)) := fun x y h =>
  (matrixCoords_mat x).symm.trans ((congrArg matrixCoords h).trans (matrixCoords_mat y))

theorem mat_right (G : Mat F) (x : Fin 8 → F) (hp : pivot G x ≠ 0) :
    mat (right G x) = (pivot G x)⁻¹ • (mat x * G) :=
  move_mat G (Sum.elim x 0) hp

theorem den_right (G : Mat F) (x : Fin 8 → F) (hp : pivot G x ≠ 0) :
    den (right G x) = (pivot G x)⁻¹^3*(den x*G.det) := by
  rw [den,mat_right G x hp,Matrix.det_smul,Matrix.det_mul,Fintype.card_fin]
  rfl

theorem product_jet (M : Mat F) (p : Fin 8 → F) (i j : Fin 3) :
    QuarticJet p (fun x => (mat x * M) i j)
      (fun u => (tangent u * M) i j) := by
  have hm (l : Fin 3) :
      QuarticJet p (fun x => mat x i l)
        (fun u => tangent u i l) := by
    simp only [mat,Matrix.add_apply]
    have ht : QuarticJet p (fun x => tangent x i l)
        (fun u => tangent u i l) := by
      fin_cases i <;> fin_cases l <;>
        first | exact QuarticJet.const p 0 | exact QuarticJet.coord p _
    simpa only [zero_add] using (QuarticJet.const p ((1 : Mat F) i l)).add ht
  have h (l : Fin 3) : QuarticJet p (fun x => mat x i l * M l j)
      (fun u => tangent u i l * M l j) := by
    apply ((hm l).mul (QuarticJet.const _ (M l j))).congr
    intro u
    rw [mul_zero,zero_add,mul_comm]
  simp only [Matrix.mul_apply,Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

def rightD (G : Mat F) (x u : Fin 8 → F) (i : Fin 8) :=
  (pivot G x)⁻¹ * (tangent u * G) (slot i).1 (slot i).2 -
    (mat x * G) (slot i).1 (slot i).2 * (pivot G x)⁻¹^2 * (tangent u * G) 2 2

def bottom (G : Mat F) (x : Fin 8 → F) : Matrix (Fin 2) (Fin 2) F :=
  fun i j => pivot G x * G (Fin.castSucc j) (Fin.castSucc i) -
    (mat x * G) 2 (Fin.castSucc i) * G (Fin.castSucc j) 2

theorem bottom_det (G : Mat F) (x : Fin 8 → F) :
    (bottom G x).det = pivot G x * G.det := by
  simp [bottom,Matrix.det_fin_two,Matrix.det_fin_three,pivot,mat,tangent,
    Matrix.mul_apply,Fin.sum_univ_three]
  ring

/-- Two complete rows and one two-coordinate projective row contribute
the powers 3, 3, and 3 of the pivot in the denominator. -/
theorem right_det (G : Mat F) (x : Fin 8 → F) (hp : pivot G x ≠ 0)
    (L : (Fin 8 → F) →L[F] (Fin 8 → F)) (hl : ∀ u i, L u i = rightD G x u i) :
    L.det = G.det^3 / (pivot G x)^9 := by
  let D := (LinearMap.toMatrix' L.toLinearMap).submatrix moveBlock moveBlock
  let B := D.submatrix Sum.inl Sum.inr
  let A := (pivot G x)⁻¹ • Gᵀ
  have he : D = fromBlocks (fromBlocks A 0 0 A) B 0 ((pivot G x)⁻¹^2 • bottom G x) := by
    ext i j
    rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
      first | rfl | (fin_cases i <;> fin_cases j)
    all_goals
      simp only [D,submatrix_apply,LinearMap.toMatrix'_apply,
        ContinuousLinearMap.coe_coe,hl]
      simp [moveBlock,Equiv.ofBijective,rightD,bottom,slot,tangent,
        Matrix.mul_apply,Fin.sum_univ_three,A]
    all_goals field_simp
  change LinearMap.det L.toLinearMap = _
  rw [←LinearMap.det_toMatrix',←det_submatrix_equiv_self moveBlock]
  change D.det = _
  rw [he,det_fromBlocks_zero₂₁,det_fromBlocks_zero₂₁]
  simp only [A,Matrix.det_smul,Matrix.det_transpose,Fintype.card_fin,bottom_det]
  field_simp

theorem right_derivative (G : Mat F) (x : Fin 8 → F) (hp : pivot G x ≠ 0) :
    ∃ L : (Fin 8 → F) →L[F] (Fin 8 → F), HasStrictFDerivAt (right G) L x ∧
      L.det = G.det^3 / (pivot G x)^9 := by
  have h (i : Fin 8) : QuarticJet x (fun y => right G y i) (fun u => rightD G x u i) := by
    apply ((((product_jet G x 2 2).inv hp).mul (product_jet G x (slot i).1 (slot i).2)).sub
      (QuarticJet.const _ (diagonalOne i))).congr
    intro u
    simp [rightD,pivot,sub_eq_add_neg]
    ring
  unfold QuarticJet at h
  choose L hL he using h
  exact ⟨ContinuousLinearMap.pi L,hasStrictFDerivAt_pi.mpr hL,
    right_det _ _ hp _ (fun u i => he i u)⟩

theorem pivot_inv (G H : Mat F) (hi : G*H=1) (x : Fin 8→F)
    (hp : pivot G x≠0) : pivot H (right G x)=(pivot G x)⁻¹ := by
  have he (y : Fin 8→F) : pivot H y=(mat y * H) 2 2 := rfl
  rw [he,mat_right _ _ hp,Matrix.smul_mul,Matrix.mul_assoc,hi,Matrix.mul_one]
  change (pivot G x)⁻¹ * (mat x) 2 2 = _
  rw [show (mat x) 2 2 = 1 by simp [mat,tangent],mul_one]

theorem right_inv (G H : Mat F) (hi : G*H=1) (x : Fin 8→F)
    (hp : pivot G x≠0) : right H (right G x)=x := by
  have he := pivot_inv G H hi x hp
  apply mat_inj
  rw [mat_right _ _ (he.trans_ne (inv_ne_zero hp)),he,inv_inv,mat_right _ _ hp,
    Matrix.smul_mul,Matrix.mul_assoc,hi,Matrix.mul_one,smul_smul,mul_inv_cancel₀ hp,one_smul]

def domain (G : Mat F) : Set (Fin 8→F) := {x | pivot G x≠0}

theorem right_injOn (G H : Mat F) (hi : G*H=1) :
    InjOn (right G) (domain G) := by
  intro x hx y hy h
  exact (right_inv G H hi x hx).symm.trans ((congrArg (right H) h).trans (right_inv G H hi y hy))

theorem right_image (G H : Mat F) (hi : G*H=1) (hi' : H*G=1) :
    right G '' domain G=domain H := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (pivot_inv G H hi x hx).trans_ne (inv_ne_zero hx)
  · intro hy
    exact ⟨right H y,(pivot_inv H G hi' y hy).trans_ne (inv_ne_zero hy),right_inv H G hi' y hy⟩

end

section
variable {F : Type} [NontriviallyNormedField F]

def jac (G : Mat F) (d : ℕ) (x : Fin 8→F) :=
  ENNReal.ofReal (‖G.det^3/(pivot G x)^9‖^d)

def density (d : ℕ) (x : Fin 8→F) :=
  ENNReal.ofReal (‖den x‖⁻¹^(3*d))

theorem jac_density (G : Mat F) (hg : G.det≠0) (d : ℕ)
    (x : Fin 8→F) (hp : pivot G x≠0) :
    jac G d x * density d (right G x)=density d x := by
  unfold jac density
  rw [←ENNReal.ofReal_mul (by positivity),den_right _ _ hp,norm_div,norm_pow,norm_pow,
    norm_mul,norm_mul,norm_pow,norm_inv,pow_mul,pow_mul,←mul_pow]
  have hn := norm_ne_zero_iff.mpr hg
  have ht := norm_ne_zero_iff.mpr hp
  congr 2
  rw [mul_inv,mul_inv,←inv_pow,inv_inv]
  field_simp

theorem product_continuous (G : Mat F) (i j : Fin 3) :
    Continuous (fun x : Fin 8 → F => (mat x * G) i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp (mat_continuous.mul continuous_const))

theorem pivot_continuous (G : Mat F) : Continuous (pivot G) := product_continuous _ 2 2

theorem den_continuous : Continuous (den (F:=F)) := mat_continuous.matrix_det

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem right_measurable (G : Mat F) : Measurable (right G) := by
  apply Measurable.of_eval
  intro i
  exact ((pivot_continuous G).measurable.inv.mul
    (product_continuous G (slot i).1 (slot i).2).measurable).sub measurable_const

theorem jac_measurable (G : Mat F) (d : ℕ) : Measurable (jac G d) := by
  unfold jac
  have h := (pivot_continuous G).measurable
  fun_prop

theorem density_measurable (d : ℕ) : Measurable (density (F:=F) d) := by
  unfold density
  have h := den_continuous (F:=F)
  fun_prop

theorem domain_measurable (G : Mat F) : MeasurableSet (domain G) :=
  (isOpen_ne_fun (pivot_continuous G) continuous_const).measurableSet

variable [CompleteSpace F] [LocallyCompactSpace F]

theorem domain_ae (G : Mat F) (hg : G.det ≠ 0)
    (μ : Measure F) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin 8 => μ), x ∈ domain G := by
  let L : (Fin 8 → F) →ₗ[F] F :=
    G 0 2 • LinearMap.proj 6 + G 1 2 • LinearMap.proj 7
  have hp (x : Fin 8 → F) : pivot G x = L x + G 2 2 := by
    simp [pivot,Matrix.mul_apply,Fin.sum_univ_three,mat,tangent,L,mul_comm]
  by_cases hn : G 0 2 = 0 ∧ G 1 2 = 0
  · have h : G 2 2 ≠ 0 := by
      intro hz
      exact hg (by simp [Matrix.det_fin_three,hn.1,hn.2,hz])
    exact Eventually.of_forall (fun x => by simp [domain,hp,L,hn.1,hn.2,h])
  have hs : Function.Surjective L := by
    intro y
    by_cases h : G 0 2 = 0
    · have h' : G 1 2 ≠ 0 := fun h' => hn ⟨h,h'⟩
      exact ⟨fun _ => (G 1 2)⁻¹*y,by simp [L,h,←mul_assoc,mul_inv_cancel₀ h']⟩
    · refine ⟨Pi.single 6 ((G 0 2)⁻¹*y),?_⟩
      simp [L,←mul_assoc,mul_inv_cancel₀ h]
  have h := (ae_comp_linearMap_mem_iff L (Measure.pi (fun _ : Fin 8 => μ)) μ hs
    (measurableSet_singleton (-G 2 2)).compl).mpr (μ.ae_ne _)
  filter_upwards [h] with x hx
  change pivot G x ≠ 0
  rw [hp]
  exact fun he => hx (eq_neg_of_add_eq_zero_left he)

theorem right_map_density_of_jac (G H : Mat F)
    (hg : G.det≠0) (hh : H.det≠0) (hi : G*H=1) (hi' : H*G=1)
    (d : ℕ) (μ : Measure F) [μ.IsAddHaarMeasure]
    (h : let ν := Measure.pi (fun _ : Fin 8=>μ)
         Measure.map (right G) ((ν.restrict (domain G)).withDensity (jac G d))=
           ν.restrict (right G '' domain G)) :
    Measure.map (right G) ((Measure.pi (fun _ : Fin 8=>μ)).withDensity (density d))=
      (Measure.pi (fun _ : Fin 8=>μ)).withDensity (density d) := by
  let ν := Measure.pi (fun _ : Fin 8=>μ)
  have he (M : Mat F) (hm : M.det≠0) : ν.restrict (domain M)=ν :=
    Measure.restrict_eq_self_of_ae_mem (domain_ae M hm μ)
  change Measure.map _ ((ν.restrict (domain G)).withDensity _)=ν.restrict _ at h
  rw [he G hg,right_image G H hi hi',he H hh] at h
  have hw : jac G d * (density d ∘ right G) =ᵐ[ν] density d :=
    (domain_ae G hg μ).mono (fun x hx=>jac_density G hg d x hx)
  have he' := QuarticPGLChart.density_map (ν.withDensity (jac G d)) (right G) (right_measurable G)
    (density d) (density_measurable d)
  rw [h,←withDensity_mul _ (jac_measurable G d)
    ((density_measurable d).comp (right_measurable G)),withDensity_congr_ae hw] at he'
  exact he'.symm

end

section
variable {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem right_cov (G H : Mat F) (hi : G*H=1)
    (d : ℕ) (hd : ∀ L : (Fin 8→F)→L[F](Fin 8→F), |(L.restrictScalars ℝ).det|=‖L.det‖^d)
    (ν : Measure (Fin 8→F)) [ν.IsAddHaarMeasure] :
    Measure.map (right G) ((ν.restrict (domain G)).withDensity (jac G d))=
      ν.restrict (right G '' domain G) := by
  choose L hL hdet using fun x (hx : x∈domain G)=>right_derivative G x hx
  let D (x : Fin 8→F) := if hx : x∈domain G then (L x hx).restrictScalars ℝ else 0
  have hD (x : Fin 8→F) (hx : x∈domain G) :
      HasFDerivWithinAt (right G) (D x) (domain G) x := by
    simpa [D,hx] using ((hL x hx).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt (s:=domain G)
  have he : (fun x=>ENNReal.ofReal |(D x).det|) =ᵐ[ν.restrict (domain G)] jac G d := by
    filter_upwards [ae_restrict_mem (domain_measurable G)] with x hx
    simp only [D,dite_eq_left hx,hd,hdet x hx,jac]
  rw [←withDensity_congr_ae he]
  exact map_withDensity_abs_det_fderiv_eq_addHaar ν (domain_measurable G).nullMeasurableSet
    hD (right_injOn G H hi)

theorem right_map_density (g : GL (Fin 3) F)
    (d : ℕ) (hd : ∀ L : (Fin 8→F)→L[F](Fin 8→F), |(L.restrictScalars ℝ).det|=‖L.det‖^d)
    (μ : Measure F) [μ.IsAddHaarMeasure] :
    Measure.map (right g.val) ((Measure.pi (fun _ : Fin 8=>μ)).withDensity (density d))=
      (Measure.pi (fun _ : Fin 8=>μ)).withDensity (density d) := by
  apply right_map_density_of_jac g.val (g⁻¹).val g.det_ne_zero (g⁻¹).det_ne_zero g.val_inv g.inv_val
  exact right_cov _ _ g.val_inv d hd _

end

theorem real_det (L : (Fin 8→ℝ)→L[ℝ](Fin 8→ℝ)) : |(L.restrictScalars ℝ).det|=‖L.det‖^1 := by
  rw [pow_one,Real.norm_eq_abs]
  rfl

theorem complex_det (L : (Fin 8→ℂ)→L[ℂ](Fin 8→ℂ)) : |(L.restrictScalars ℝ).det|=‖L.det‖^2 := by
  rw [complexContinuousLinearMap_realDet,abs_of_nonneg (sq_nonneg _)]

section
variable {F : Type} [NontriviallyNormedField F]

def regular (F : Type) [NontriviallyNormedField F] : Set (Fin 8→F) := {x | den x≠0}

theorem regular_open : IsOpen (regular F) :=
  isOpen_ne_fun den_continuous continuous_const

theorem mat_det_ne (x : regular F) : (mat x.val).det≠0 := by
  exact x.property

def lift (x : regular F) : GL (Fin 3) F :=
  GeneralLinearGroup.mkOfDetNeZero (mat x.val) (mat_det_ne x)

def point (x : regular F) : (PGL(Fin 3,F))ᵐᵒᵖ :=
  op (ProjGenLinGroup.mk (lift x))

def chart (x : Fin 8→F) : (PGL(Fin 3,F))ᵐᵒᵖ :=
  if hx : x∈regular F then point ⟨x,hx⟩ else 1

theorem point_continuous : Continuous (point (F:=F)) := by
  have hc : Continuous (fun x : regular F=>mat x.val) := mat_continuous.comp continuous_subtype_val
  have h : Continuous (lift (F:=F)) := by
    apply Units.continuous_iff.mpr
    refine ⟨hc,?_⟩
    simp_rw [GeneralLinearGroup.coe_inv,Matrix.inv_def,Ring.inverse_eq_inv]
    exact (hc.matrix_det.inv₀ mat_det_ne).smul hc.matrix_adjugate
  exact MulOpposite.opHomeomorph.continuous.comp (projectiveGL_mk_continuous.comp h)

theorem point_injective : Function.Injective (point (F:=F)) := by
  intro x y h
  obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp (op_injective h)
  have he : mat y.val=(u:F) • mat x.val := by
    apply Matrix.ext
    intro i j
    change (lift y).val i j=_
    rw [←hu,generalLinear_right_scalar_entry]
    rfl
  have h1 : (u:F)=1 := by
    have h11 := congrArg (fun M=>M 2 2) he
    simpa [mat,tangent] using h11.symm
  rw [h1,one_smul] at he
  exact Subtype.ext (mat_inj he.symm)

theorem chart_eq {x : Fin 8→F} (hx : x∈regular F) : chart x=point ⟨x,hx⟩ :=
  dite_eq_left hx

theorem chart_injOn : InjOn (chart (F:=F)) (regular F) := by
  intro x hx y hy h
  rw [chart_eq hx,chart_eq hy] at h
  exact congrArg Subtype.val (point_injective h)

theorem chart_right (g : GL (Fin 3) F) (x : Fin 8→F) (hx : x∈regular F)
    (hp : pivot g.val x≠0) :
    chart (right g.val x)=op (ProjGenLinGroup.mk g)*chart x := by
  have hy : right g.val x∈regular F :=
    (den_right _ _ hp).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp))
      (mul_ne_zero hx g.det_ne_zero))
  rw [chart_eq hy,chart_eq hx,point,point,←op_mul,←map_mul]
  apply congrArg op
  symm
  apply ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨Units.mk0 (pivot g.val x)⁻¹ (inv_ne_zero hp),?_⟩
  apply Units.ext
  ext i j
  rw [generalLinear_right_scalar_entry]
  exact (congrArg (fun M : Mat F => M i j) (mat_right _ _ hp)).symm

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [MeasurableSpace (PGL(Fin 3,F))ᵐᵒᵖ] [BorelSpace (PGL(Fin 3,F))ᵐᵒᵖ]

theorem chart_measurable : Measurable (chart (F:=F)) := by
  have hc : ContinuousOn (chart (F:=F)) (regular F) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (regular F).domRestrict chart=point := by
      funext x
      exact chart_eq x.property
    rw [he]
    exact point_continuous
  have he : chart (F:=F)=(regular F).piecewise chart (fun _=>1) := by
    funext x
    by_cases hx : x∈regular F <;> simp [hx,chart]
  rw [he]
  exact hc.measurable_piecewise continuous_const.continuousOn regular_open.measurableSet

end

section
variable {F : Type} [NontriviallyNormedField F]
variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [MeasurableSpace (PGL(Fin 3,F))ᵐᵒᵖ] [BorelSpace (PGL(Fin 3,F))ᵐᵒᵖ]

def weight (μ : Measure F) (d : ℕ) : Measure (Fin 8→F) :=
  (Measure.pi (fun _ : Fin 8=>μ)).withDensity (density d)

def groupMeasure (μ : Measure F) (d : ℕ) : Measure (PGL(Fin 3,F))ᵐᵒᵖ :=
  (weight μ d).map chart

omit [MeasurableSpace (PGL(Fin 3,F))ᵐᵒᵖ] [BorelSpace (PGL(Fin 3,F))ᵐᵒᵖ] in
theorem regular_ae (μ : Measure F) {d : ℕ} (hd : 0<d) :
    ∀ᵐ x ∂weight μ d,x∈regular F := by
  apply (ae_withDensity_iff (density_measurable d)).mpr
  exact Eventually.of_forall (fun x hx he=>hx (by
    change den x=0 at he
    simp [density,he,Nat.ne_of_gt hd]))

theorem groupMeasure_ne_zero [LocallyCompactSpace F] (μ : Measure F) [μ.IsAddHaarMeasure] (d : ℕ) :
    groupMeasure μ d≠0 := by
  rw [Ne,←Measure.measure_univ_eq_zero,groupMeasure,Measure.map_apply chart_measurable MeasurableSet.univ,
    Set.preimage_univ,weight,withDensity_apply_eq_zero (density_measurable d),Set.inter_univ]
  have hsub : regular F ⊆ {x | density d x≠0} := by
    intro x hx
    have hn : 0<‖den x‖ := norm_pos_iff.mpr hx
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0<‖den x‖⁻¹^(3*d))).ne'
  have hm : (regular F).Nonempty := ⟨0,by simp [regular,den]⟩
  exact (lt_of_lt_of_le (regular_open.measure_pos _ hm) (measure_mono hsub)).ne'

end

section
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace F] [LocallyCompactSpace E]

theorem right_map_density_transfer (e : F ≃+* E) (he : Isometry e)
    (d : ℕ) (μ : Measure F) [μ.IsAddHaarMeasure]
    (h : ∀ (ν : Measure E) [ν.IsAddHaarMeasure] (g : GL (Fin 3) E),
      Measure.map (right g.val) (weight ν d)=weight ν d)
    (g : GL (Fin 3) F) : Measure.map (right g.val) (weight μ d)=weight μ d := by
  let f := fun (x : Fin 8→F) i=>e (x i)
  have hf : Continuous f := continuous_pi fun i=>he.continuous.comp (continuous_apply i)
  have hi : Function.Injective f := fun _ _ hx=>funext (fun i=>e.injective (congrFun hx i))
  have he' : Isometry e.symm := by
    intro a b
    rw [←he.edist_eq,e.apply_symm_apply,e.apply_symm_apply]
  let ν := μ.map e
  let : ν.IsAddHaarMeasure := e.toAddEquiv.isAddHaarMeasure_map μ he.continuous he'.continuous
  let g' := GeneralLinearGroup.map e.toRingHom g
  have ha : f ∘ right g.val=right g'.val ∘ f := by
    funext x i
    have hm : e ((mat x * g.val) (slot i).1 (slot i).2) =
        (mat (f x) * g'.val) (slot i).1 (slot i).2 := by
      have heq : (mat x * g.val).map e.toRingHom =
          mat (QuarticArchChart.coords e 8 x) * g'.val := by
        rw [Matrix.map_mul,coords_mat]
        rfl
      exact congrArg (fun M : Mat E => M (slot i).1 (slot i).2) heq
    have hp : e (pivot g.val x) = pivot g'.val (f x) := by
      have heq : (mat x * g.val).map e.toRingHom =
          mat (QuarticArchChart.coords e 8 x) * g'.val := by
        rw [Matrix.map_mul,coords_mat]
        rfl
      exact congrArg (fun M : Mat E => M 2 2) heq
    change e (right g.val x i) = right g'.val (f x) i
    rw [right,right,map_sub,map_mul,map_inv₀,hp,hm]
    simp [diagonalOne,apply_ite e]
  have hb : density d ∘ f=density d := by
    funext x
    have hv : den (f x)=e (den x) := by
      change (mat (QuarticArchChart.coords e 8 x)).det = e.toRingHom (mat x).det
      rw [←coords_mat]
      exact (e.toRingHom.map_det _).symm
    simp only [Function.comp_apply,density,hv,he.norm_map_of_map_zero (map_zero e)]
  have hp : (Measure.pi (fun _ : Fin 8=>μ)).map f=Measure.pi (fun _ : Fin 8=>ν) :=
    Measure.pi_map_pi (μ:=fun _ : Fin 8=>μ) (f:=fun _=>e) (fun _=>he.continuous.measurable.aemeasurable)
  have hw : (weight μ d).map f=weight ν d := by
    have ht := QuarticPGLChart.density_map (Measure.pi (fun _ : Fin 8=>μ)) f hf.measurable (density d) (density_measurable d)
    rw [hp,hb] at ht
    exact ht.symm
  apply (hf.measurableEmbedding hi).map_injective
  rw [Measure.map_map hf.measurable (right_measurable g.val),ha,
    ←Measure.map_map (right_measurable g'.val) hf.measurable,hw,h ν g']

end

theorem chart_continuousOn {F : Type} [NontriviallyNormedField F] :
    ContinuousOn (chart (F:=F)) (regular F) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (regular F).domRestrict chart=point := by
    funext x
    exact chart_eq x.property
  rw [he]
  exact point_continuous

section
open QuarticArchChart
variable {K : Type} [Field K] [NumberField K]
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper mixedPlaceVolume_haar

local instance placeMeasurable (v : InfinitePlace K) : MeasurableSpace (PGL(Fin 3,v.Completion))ᵐᵒᵖ :=
  borel _
local instance placeBorel (v : InfinitePlace K) : BorelSpace (PGL(Fin 3,v.Completion))ᵐᵒᵖ :=
  ⟨rfl⟩

omit [NumberField K] in
theorem completion_invariant (v : InfinitePlace K)
    (μ : Measure v.Completion) [μ.IsAddHaarMeasure] (g : GL (Fin 3) v.Completion) :
    Measure.map (right g.val) (weight μ v.mult)=weight μ v.mult := by
  rcases v.isReal_or_isComplex with hr|hc
  · rw [hr.mult_eq_one]
    exact right_map_density_transfer (Completion.ringEquivRealOfIsReal hr)
      (Completion.isometryEquivRealOfIsReal hr).isometry_toFun 1 μ
      (fun ν _ g=>right_map_density g 1 real_det ν) g
  · rw [hc.mult_eq_two]
    exact right_map_density_transfer (Completion.ringEquivComplexOfIsComplex hc)
      (Completion.isometryEquivComplexOfIsComplex hc).isometry_toFun 2 μ
      (fun ν _ g=>right_map_density g 2 complex_det ν) g

abbrev ArchSource (K : Type) [Field K] := ∀ v : InfinitePlace K, Fin 8→v.Completion

def archChart (x : ArchSource K) : CubicArchGroup K := fun v=>chart (x v)

def archRegular (K : Type) [Field K] : Set (ArchSource K) :=
  {x | ∀ v,x v∈regular v.Completion}

def archWeight (μ : ∀ v : InfinitePlace K,Measure v.Completion) : Measure (ArchSource K) :=
  Measure.pi (fun v=>weight (μ v) v.mult)

theorem measurable_pi_borel {ι : Type} [Countable ι] {Y : ι→Type}
    [∀ i,TopologicalSpace (Y i)] [∀ i,SecondCountableTopology (Y i)]
    [∀ i,MeasurableSpace (Y i)] [∀ i,BorelSpace (Y i)] {X : Type} [MeasurableSpace X]
    {f : X→∀ i,Y i} (h : ∀ i,Measurable (fun x=>f x i)) :
    @Measurable X (∀ i,Y i) _ (borel _) f := by
  have h' : Measurable f := Measurable.of_eval h
  rwa [←BorelSpace.measurable_eq]

theorem archChart_measurable : Measurable (archChart (K:=K)) := by
  let (v : InfinitePlace K) : SecondCountableTopology (PGL(Fin 3,v.Completion))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact measurable_pi_borel (Y:=fun v : InfinitePlace K=>(PGL(Fin 3,v.Completion))ᵐᵒᵖ) (f:=archChart) (fun v=>(chart_measurable (F:=v.Completion)).comp
    (measurable_pi_apply (X:=fun v : InfinitePlace K=>Fin 8→v.Completion) v))

theorem archRegular_measurable : MeasurableSet (archRegular K) := by
  rw [archRegular,Set.ofPred_forall]
  exact MeasurableSet.iInter fun v=>regular_open.measurableSet.preimage (measurable_pi_apply v)

omit [NumberField K] in
theorem archChart_continuousOn : ContinuousOn (archChart (K:=K)) (archRegular K) := by
  apply continuousOn_pi.mpr
  intro v
  exact chart_continuousOn.comp (continuous_apply v).continuousOn (fun _ hx=>hx v)

omit [NumberField K] in
theorem archChart_injOn : InjOn (archChart (K:=K)) (archRegular K) := by
  intro x hx y hy he
  exact funext fun v=>chart_injOn (hx v) (hy v) (congrFun he v)

variable (μ : ∀ v : InfinitePlace K,Measure v.Completion) [∀ v,(μ v).IsAddHaarMeasure]

theorem archRegular_ae : ∀ᵐ x ∂archWeight μ,x∈archRegular K := by
  let (v : InfinitePlace K) : SigmaFinite (weight (μ v) v.mult) :=
    SigmaFinite.withDensity_of_ne_top' (fun _=>ENNReal.ofReal_ne_top)
  exact ae_all_iff.mpr (fun v=>
    (Measure.tendsto_eval_ae_ae (μ:=fun v=>weight (μ v) v.mult) (i:=v)).eventually
      (regular_ae (μ v) v.mult_pos))

theorem archChart_invariant :
    (Measure.map (archChart (K:=K)) (archWeight μ)).IsMulLeftInvariant := by
  constructor
  intro z
  choose g hg using fun v=>ProjGenLinGroup.mk_surjective (z v).unop
  let T := fun (x : ArchSource K) v=>right (g v).val (x v)
  have hT : Measurable T :=
    Measurable.of_eval (fun v=>(right_measurable _).comp (measurable_pi_apply v))
  let ρ := fun v=>weight (μ v) v.mult
  let (v : InfinitePlace K) : SigmaFinite (ρ v) :=
    SigmaFinite.withDensity_of_ne_top' (fun _=>ENNReal.ofReal_ne_top)
  let (v : InfinitePlace K) : SigmaFinite ((ρ v).map (right (g v).val)) := by
    rw [show (ρ v).map (right (g v).val)=ρ v from completion_invariant v (μ v) (g v)]
    infer_instance
  have hν : (archWeight μ).map T=archWeight μ := by
    have h := Measure.pi_map_pi (μ:=ρ) (f:=fun v=>right (g v).val)
      (fun v=>(right_measurable _).aemeasurable)
    exact h.trans (congrArg Measure.pi (funext fun v=>completion_invariant v (μ v) (g v)))
  have hp : ∀ᵐ x ∂archWeight μ,∀ v,x v∈domain (g v).val := by
    apply ae_all_iff.mpr
    intro v
    apply (Measure.tendsto_eval_ae_ae (μ:=ρ) (i:=v)).eventually
    exact (ae_withDensity_iff (density_measurable v.mult)).mpr <|
      (domain_ae _ (g v).det_ne_zero (μ v)).mono (fun _ hx _=>hx)
  have he : (fun y=>z*y) ∘ archChart =ᵐ[archWeight μ] archChart ∘ T := by
    filter_upwards [archRegular_ae μ,hp] with x hx hx'
    funext v
    have e : z v=op (ProjGenLinGroup.mk (g v)) := (unop_injective (hg v)).symm
    change z v*chart (x v)=chart (right (g v).val (x v))
    rw [e,chart_right _ _ (hx v) (hx' v)]
  rw [Measure.map_map (measurable_const_mul z) archChart_measurable,Measure.map_congr he,
    ←Measure.map_map archChart_measurable hT,hν]

theorem archChart_scale :
    ∃ C : ℝ≥0∞,C≠0 ∧ C≠⊤ ∧
      Measure.map archChart (archWeight μ)=C • cubicArchHaarMeasure K := by
  let (v : InfinitePlace K) : SigmaFinite (weight (μ v) v.mult) :=
    SigmaFinite.withDensity_of_ne_top' (fun _=>ENNReal.ofReal_ne_top)
  let : SigmaFinite (archWeight μ) := by unfold archWeight; infer_instance
  let : SigmaFinite (Measure.map archChart (archWeight μ)) :=
    QuarticPGLChart.sigmaFinite_map_of_injOn _ archRegular_measurable (archRegular_ae μ) _ archChart_measurable
      archChart_continuousOn archChart_injOn
  let : (Measure.map archChart (archWeight μ)).IsMulLeftInvariant := archChart_invariant μ
  apply QuarticPGLChart.invariant_scale _ _ _ (NeZero.ne _)
  rw [Ne,←Measure.measure_univ_eq_zero,Measure.map_apply archChart_measurable MeasurableSet.univ,
    Set.preimage_univ,archWeight,Measure.pi_univ]
  apply Finset.prod_ne_zero_iff.mpr
  intro v _
  have h := groupMeasure_ne_zero (μ v) v.mult
  rw [Ne,←Measure.measure_univ_eq_zero,groupMeasure,Measure.map_apply chart_measurable MeasurableSet.univ,
    Set.preimage_univ] at h
  exact h

theorem archChart_cut {S : Set (ArchSource K)} (hs : MeasurableSet S) (hsub : S⊆archRegular K) :
    Measure.map archChart ((archWeight μ).restrict S)=
      (Measure.map archChart (archWeight μ)).restrict (archChart '' S) :=
  QuarticPGLChart.map_restrict_image_of_injOn _ (archRegular_ae μ) _ archChart_measurable
    archChart_continuousOn archChart_injOn hs hsub

def archWindow (K : Type) [Field K] (d : ℝ) : Set (ArchSource K) :=
  Set.pi Set.univ (fun v=>parameters (F:=v.Completion) d)

omit [NumberField K] in
theorem archWindow_compact (d : ℝ) : IsCompact (archWindow K d) :=
  isCompact_univ_pi fun _ => parameters_compact _

omit [NumberField K] in
theorem chart_window {F : Type} [NontriviallyNormedField F] (d : ℝ)
    (hd : ∀ M : Mat F, cubicWindowBox d M → M.det ≠ 0) :
    chart '' parameters d = cubicWindowPlace F d := by
  ext g
  constructor
  · rintro ⟨t,⟨N,hN⟩,rfl⟩
    have ht : t ∈ regular F := hd _ hN.1
    exact ⟨lift ⟨t,ht⟩,GeneralLinearGroup.mkOfDetNeZero _ (hd _ hN.2.1),hN,chart_eq ht⟩
  · intro hg
    obtain ⟨t,ht,G,hG,rfl⟩ := window_coordinates hg
    have hn : t ∈ regular F := hd _ ht.choose_spec.1
    refine ⟨t,ht,?_⟩
    rw [chart_eq hn,point,show lift ⟨t,hn⟩ = G from Units.ext hG.symm]

omit [NumberField K] in
theorem archWindow_regular (d : ℝ)
    (hd : ∀ v : InfinitePlace K, ∀ M : Mat v.Completion, cubicWindowBox d M → M.det ≠ 0) :
    archWindow K d ⊆ archRegular K :=
  fun _ hx v => hd v _ (hx v (mem_univ _)).choose_spec.1

theorem archWindow_image (d : ℝ)
    (hd : ∀ v : InfinitePlace K, ∀ M : Mat v.Completion, cubicWindowBox d M → M.det ≠ 0) :
    archChart '' archWindow K d = cubicSmallWindow K d := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩ v _
    change chart (x v) ∈ cubicWindowPlace v.Completion d
    rw [←chart_window _ (hd v)]
    exact ⟨x v,hx v (mem_univ _),rfl⟩
  · intro hz
    have h (v : InfinitePlace K) : z v ∈ chart '' parameters d := by
      rw [chart_window _ (hd v)]
      exact hz v (mem_univ _)
    choose x hx he using h
    exact ⟨x,fun v _ => hx v,funext he⟩

open CubicFiniteProduct CubicSiegel

def mixedMeasure (K : Type) [Field K] [NumberField K] : Measure (CubicArchGroup K) :=
  Measure.map archChart (archWeight (K:=K) mixedPlaceVolume)

theorem mixedMeasure_scale (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ mixedMeasure K = C • cubicArchHaarMeasure K :=
  archChart_scale mixedPlaceVolume

theorem archWindow_mass (K : Type) [Field K] [NumberField K] (d : ℝ) :
    archWeight (K:=K) mixedPlaceVolume (archWindow K d) = archParameterMass K d := by
  let (v : InfinitePlace K) : SigmaFinite (weight (mixedPlaceVolume v) v.mult) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  rw [archWeight,archWindow,Measure.pi_pi,archParameterMass]
  apply Finset.prod_congr rfl
  intro v _
  rw [weight,withDensity_apply _ (parameters_compact d).isClosed.measurableSet,placeMass]
  refine lintegral_congr fun t => ?_
  rw [density,den,norm_pow,norm_inv,pow_mul]

theorem window_mass (d : ℝ)
    (hdet : ∀ v : InfinitePlace K, ∀ M : Mat v.Completion, cubicWindowBox d M → M.det ≠ 0) :
    archParameterMass K d = mixedMeasure K (cubicSmallWindow K d) := by
  have h := archChart_cut mixedPlaceVolume (archWindow_compact d).isClosed.measurableSet
    (archWindow_regular d hdet)
  rw [archWindow_image d hdet] at h
  have he := congrArg (fun ν : Measure (CubicArchGroup K) => ν univ) h
  rw [Measure.map_apply archChart_measurable MeasurableSet.univ,Set.preimage_univ,
    Measure.restrict_apply_univ,Measure.restrict_apply_univ,archWindow_mass] at he
  exact he

theorem ratio_spec (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ mixedMeasure K = C • cubicArchHaarMeasure K ∧
      ∀ d : ℝ, 0 < d →
      (∀ v : InfinitePlace K, ∀ M : Mat v.Completion, cubicWindowBox d M → M.det ≠ 0) →
      archParameterMass K d / cubicArchHaarMeasure K (cubicSmallWindow K d) = C := by
  obtain ⟨C,h₀,h₁,hC⟩ := mixedMeasure_scale K
  refine ⟨C,h₀,h₁,hC,?_⟩
  intro d hd hdet
  obtain ⟨hw,hw'⟩ := cubicSmallWindow_haar d hd hdet
  rw [window_mass d hdet,hC,Measure.smul_apply,smul_eq_mul,ENNReal.mul_div_cancel_right hw hw']

/-- The class sum retains the actual adelic representatives and uses
covolumes for the gauge obtained from the mixed embedding. -/
def canonicalRatio (K : Type) [Field K] [NumberField K] : ℝ :=
  (∑' q : CubicAdelicClass K,
    (MeasureTheory.covolume (cubicBetaArchGroup (cubicAdelicNormalizedBeta q)) (CubicArchGroup K)
      (mixedMeasure K)).toReal) *
    (∏' v : FinitePrime K,representationGoodFactor (primeNorm v) 3) /
      (ZLattice.covolume (mixedEmbedding.integerLattice K))^8

theorem domain_chart (d : ℝ) (hd : 0 < d)
    (hdet : ∀ v : InfinitePlace K, ∀ M : Mat v.Completion, cubicWindowBox d M → M.det ≠ 0)
    (F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q)) :
    cubicDomainScale d F * pairScale K d =
      (∑' q : CubicAdelicClass K,(mixedMeasure K).real (F q).F) *
        (∏' v : FinitePrime K,representationGoodFactor (primeNorm v) 3) /
          (ZLattice.covolume (mixedEmbedding.integerLattice K))^8 := by
  obtain ⟨C,_,_,hC⟩ := mixedMeasure_scale K
  obtain ⟨hw,hw'⟩ := cubicSmallWindow_haar d hd hdet
  have hw₀ := (ENNReal.toReal_pos hw hw').ne'
  have hs (S : Set (CubicArchGroup K)) : (mixedMeasure K).real S =
      C.toReal * (cubicArchHaarMeasure K).real S := by
    rw [Measure.real_def,hC,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul]
    rfl
  simp_rw [hs]
  rw [tsum_mul_left,cubicDomainScale,pairScale,window_mass d hdet,hC,Measure.smul_apply,
    smul_eq_mul,ENNReal.toReal_mul,Measure.real_def]
  field_simp

theorem domain_canonical (d : ℝ) (hd : 0 < d)
    (hdet : ∀ v : InfinitePlace K, ∀ M : Mat v.Completion, cubicWindowBox d M → M.det ≠ 0)
    (F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q)) :
    cubicDomainScale d F * pairScale K d = canonicalRatio K := by
  rw [domain_chart d hd hdet,canonicalRatio]
  congr 2
  apply tsum_congr
  intro q
  let : Countable (cubicBetaArchGroup (cubicAdelicNormalizedBeta q)) :=
    cubicBetaArchGroup_countable _
  obtain ⟨C,_,_,hC⟩ := mixedMeasure_scale K
  rw [hC,Measure.real_def]
  have hfd : IsFundamentalDomain (cubicBetaArchGroup (cubicAdelicNormalizedBeta q))
      (F q).F (C • cubicArchHaarMeasure K) := (F q).domain.mono Measure.smul_absolutelyContinuous
  rw [hfd.covolume_eq_volume]

theorem independent {B B' d d' : ℝ} (h : GoodWindow K B d) (hd : 0 < d)
    (h' : GoodWindow K B' d') (hd' : 0 < d')
    (F G : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q)) :
    cubicDomainScale d F * pairScale K d = cubicDomainScale d' G * pairScale K d' :=
  (domain_canonical d hd h.det F).trans (domain_canonical d' hd' h'.det G).symm

theorem canonicalRatio_pos (F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q)) :
    0 < canonicalRatio K := by
  obtain ⟨r,hr,h⟩ := uniform_box (K:=K) 1 (by norm_num)
  have hw := h r le_rfl
  rw [←domain_canonical r hr hw.det F]
  exact mul_pos (cubicDomainScale_pos r hr hw.det F) (pairScale_pos hw hr)

open QuarticPoint
open scoped NNReal

/- The archimedean coordinates use the same additive measures as in the
quartic case, with twice plane area at each complex place. -/
omit [NumberField K] in
theorem weilLocalAdd_pi (v : InfinitePlace K) :
    Measure.pi (fun _ : Fin 8 => quarticWeilLocalAdd v) =
      (quarticWeilLocalScale v:ℝ≥0∞)^8 • Measure.pi (fun _ : Fin 8 => mixedPlaceVolume v) := by
  unfold quarticWeilLocalAdd
  apply Measure.pi_eq
  intro S _
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp only [Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem weilArchWeight :
    archWeight (K:=K) quarticWeilLocalAdd =
      ((2:ℝ≥0∞)^nrComplexPlaces K)^8 • archWeight (K:=K) mixedPlaceVolume := by
  let (v : InfinitePlace K) : SigmaFinite (quarticWeilLocalAdd v) := by
    unfold quarticWeilLocalAdd
    infer_instance
  let (v : InfinitePlace K) : SigmaFinite (weight (quarticWeilLocalAdd v) v.mult) :=
    SigmaFinite.withDensity_of_ne_top' (fun _=>ENNReal.ofReal_ne_top)
  let (v : InfinitePlace K) : SigmaFinite (weight (mixedPlaceVolume v) v.mult) :=
    SigmaFinite.withDensity_of_ne_top' (fun _=>ENNReal.ofReal_ne_top)
  have hh (v : InfinitePlace K) : weight (quarticWeilLocalAdd v) v.mult =
      (quarticWeilLocalScale v:ℝ≥0∞)^8 • weight (mixedPlaceVolume v) v.mult := by
    rw [weight,weilLocalAdd_pi,withDensity_smul_measure,weight]
  unfold archWeight
  apply Measure.pi_eq
  intro S _
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp_rw [hh,Measure.smul_apply,smul_eq_mul]
  rw [Finset.prod_mul_distrib,Finset.prod_pow,quarticWeilLocalScale_prod]

def weilGauge (K : Type) [Field K] [NumberField K] : Measure (CubicArchGroup K) :=
  Measure.map archChart (archWeight (K:=K) quarticWeilLocalAdd)

theorem weilGauge_eq :
    weilGauge K = ((2:ℝ≥0∞)^nrComplexPlaces K)^8 • mixedMeasure K := by
  rw [weilGauge,weilArchWeight,Measure.map_smul _ archChart_measurable.aemeasurable,
    mixedMeasure]

/-- Conversion to the discriminant and complex-place convention of Weil.
The adelic volume remains unevaluated. -/
theorem domain_weil (d : ℝ) (hd : 0 < d)
    (hdet : ∀ v : InfinitePlace K, ∀ M : Mat v.Completion, cubicWindowBox d M → M.det ≠ 0)
    (F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q)) :
    cubicDomainScale d F * pairScale K d =
      (∑' q : CubicAdelicClass K,(weilGauge K).real (F q).F) *
        (∏' v : FinitePrime K, representationGoodFactor (primeNorm v) 3) /
          (Real.sqrt |(NumberField.discr K:ℝ)|)^8 := by
  rw [domain_chart d hd hdet]
  have h (S : Set (CubicArchGroup K)) : (weilGauge K).real S =
      ((2:ℝ)^nrComplexPlaces K)^8 * (mixedMeasure K).real S := by
    rw [Measure.real_def,weilGauge_eq,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_pow,ENNReal.toReal_ofNat]
    rfl
  simp_rw [h]
  rw [tsum_mul_left,NumberField.mixedEmbedding.covolume_integerLattice]
  simp only [div_eq_mul_inv,inv_pow,_root_.mul_inv_rev,inv_inv,mul_pow]
  ring

end
end SelmerRank.CubicArchHaar
