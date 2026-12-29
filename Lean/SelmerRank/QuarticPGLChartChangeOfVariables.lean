import SelmerRank.QuarticArchChartJacobian
import SelmerRank.QuarticArchStandardWindow
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter MulOpposite
open scoped Classical ENNReal MatrixGroups Topology

namespace SelmerRank.QuarticPGLChart

section
variable {F : Type} [NontriviallyNormedField F]

def mat (x : Fin 3→F) := quarticProjectiveChartMatrix (x 0) (x 1) (x 2)

def den (x : Fin 3→F) := x 0-x 1*x 2

def pivot (G : Matrix (Fin 2) (Fin 2) F) (x : Fin 3→F) := x 2*G 0 1+G 1 1

def right (G : Matrix (Fin 2) (Fin 2) F) (x : Fin 3→F) : Fin 3→F :=
  ![(x 0*G 0 0+x 1*G 1 0)*(pivot G x)⁻¹,(x 0*G 0 1+x 1*G 1 1)*(pivot G x)⁻¹,
    (x 2*G 0 0+G 1 0)*(pivot G x)⁻¹]

theorem mat_det (x : Fin 3→F) : (mat x).det=den x := by
  rw [mat,quarticProjectiveChartMatrix,Matrix.det_fin_two_of,mul_one,den]

theorem mat_right (G : Matrix (Fin 2) (Fin 2) F) (x : Fin 3→F) (hp : pivot G x≠0) :
    mat (right G x)=(pivot G x)⁻¹ • (mat x * G) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [mat,quarticProjectiveChartMatrix,right,mul_comm _ (pivot G x)⁻¹]
  exact (inv_mul_cancel₀ hp).symm

theorem den_right (G : Matrix (Fin 2) (Fin 2) F) (x : Fin 3→F) (hp : pivot G x≠0) :
    den (right G x)=(pivot G x)⁻¹^2*(den x*G.det) := by
  rw [←mat_det,mat_right G x hp,Matrix.det_smul,Matrix.det_mul,mat_det,Fintype.card_fin]

def tangent (G : Matrix (Fin 2) (Fin 2) F) (x : Fin 3→F) : Matrix (Fin 3) (Fin 3) F :=
  !![G 0 0*(pivot G x)⁻¹,G 1 0*(pivot G x)⁻¹,-(x 0*G 0 0+x 1*G 1 0)*G 0 1*(pivot G x)⁻¹^2;
    G 0 1*(pivot G x)⁻¹,G 1 1*(pivot G x)⁻¹,-(x 0*G 0 1+x 1*G 1 1)*G 0 1*(pivot G x)⁻¹^2;
    0,0,G.det*(pivot G x)⁻¹^2]

theorem tangent_det (G : Matrix (Fin 2) (Fin 2) F) (x : Fin 3→F) :
    (tangent G x).det=G.det^2/(pivot G x)^4 := by
  simp [tangent,Matrix.det_fin_three,Matrix.det_fin_two,div_eq_mul_inv]
  ring

theorem right_derivative (G : Matrix (Fin 2) (Fin 2) F) (x : Fin 3→F) (hp : pivot G x≠0) :
    ∃ L : (Fin 3→F)→L[F](Fin 3→F),HasStrictFDerivAt (right G) L x ∧
      L.det=G.det^2/(pivot G x)^4 := by
  let p := ((QuarticJet.coord x 2).mul (QuarticJet.const x (G 0 1))).add
    (QuarticJet.const x (G 1 1))
  have hJ (i : Fin 3) : QuarticJet x (fun y=>right G y i) (fun u=>(tangent G x *ᵥ u) i) := by
    fin_cases i
    · apply QuarticJet.congr (((((QuarticJet.coord x 0).mul (QuarticJet.const x (G 0 0))).add
        ((QuarticJet.coord x 1).mul (QuarticJet.const x (G 1 0)))).mul (p.inv hp)))
      intro u
      simp [tangent,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,pivot]
      ring
    · apply QuarticJet.congr (((((QuarticJet.coord x 0).mul (QuarticJet.const x (G 0 1))).add
        ((QuarticJet.coord x 1).mul (QuarticJet.const x (G 1 1)))).mul (p.inv hp)))
      intro u
      simp [tangent,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,pivot]
      ring
    · apply QuarticJet.congr ((((QuarticJet.coord x 2).mul (QuarticJet.const x (G 0 0))).add
        (QuarticJet.const x (G 1 0))).mul (p.inv hp))
      intro u
      simp [tangent,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.det_fin_two,pivot]
      unfold pivot at hp
      field_simp
      ring
  unfold QuarticJet at hJ
  choose L hL he using hJ
  let m := ContinuousLinearMap.pi L
  have hm : LinearMap.toMatrix' m.toLinearMap=tangent G x := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change L i (Pi.single j 1)=_
    simp [he,Matrix.mulVec_single]
  refine ⟨m,hasStrictFDerivAt_pi.mpr hL,?_⟩
  change LinearMap.det m.toLinearMap=_
  rw [←LinearMap.det_toMatrix',hm,tangent_det]

theorem mat_inj : Function.Injective (mat (F:=F)) := by
  intro x y h
  funext i
  fin_cases i
  · exact congrArg (fun M=>M 0 0) h
  · exact congrArg (fun M=>M 0 1) h
  · exact congrArg (fun M=>M 1 0) h

theorem pivot_inv (G H : Matrix (Fin 2) (Fin 2) F) (hi : G*H=1) (x : Fin 3→F)
    (hp : pivot G x≠0) : pivot H (right G x)=(pivot G x)⁻¹ := by
  have he (y : Fin 3→F) : pivot H y=(mat y * H) 1 1 := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    simp [pivot,mat,quarticProjectiveChartMatrix]
  rw [he,mat_right _ _ hp,Matrix.smul_mul,Matrix.mul_assoc,hi,Matrix.mul_one]
  exact mul_one _

theorem right_inv (G H : Matrix (Fin 2) (Fin 2) F) (hi : G*H=1) (x : Fin 3→F)
    (hp : pivot G x≠0) : right H (right G x)=x := by
  have he := pivot_inv G H hi x hp
  apply mat_inj
  rw [mat_right _ _ (he.trans_ne (inv_ne_zero hp)),he,inv_inv,mat_right _ _ hp,
    Matrix.smul_mul,Matrix.mul_assoc,hi,Matrix.mul_one,smul_smul,mul_inv_cancel₀ hp,one_smul]

def domain (G : Matrix (Fin 2) (Fin 2) F) : Set (Fin 3→F) := {x | pivot G x≠0}

theorem right_injOn (G H : Matrix (Fin 2) (Fin 2) F) (hi : G*H=1) :
    InjOn (right G) (domain G) := by
  intro x hx y hy h
  exact (right_inv G H hi x hx).symm.trans ((congrArg (right H) h).trans (right_inv G H hi y hy))

theorem right_image (G H : Matrix (Fin 2) (Fin 2) F) (hi : G*H=1) (hi' : H*G=1) :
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

def jac (G : Matrix (Fin 2) (Fin 2) F) (d : ℕ) (x : Fin 3→F) :=
  ENNReal.ofReal (‖G.det^2/(pivot G x)^4‖^d)

def density (d : ℕ) (x : Fin 3→F) :=
  ENNReal.ofReal (‖den x‖⁻¹^(2*d))

theorem jac_density (G : Matrix (Fin 2) (Fin 2) F) (hg : G.det≠0) (d : ℕ)
    (x : Fin 3→F) (hp : pivot G x≠0) :
    jac G d x * density d (right G x)=density d x := by
  unfold jac density
  rw [←ENNReal.ofReal_mul (by positivity),den_right _ _ hp,norm_div,norm_pow,norm_pow,
    norm_mul,norm_mul,norm_pow,norm_inv,pow_mul,pow_mul,←mul_pow]
  have hn := norm_ne_zero_iff.mpr hg
  have ht := norm_ne_zero_iff.mpr hp
  congr 2
  rw [mul_inv,mul_inv,←inv_pow,inv_inv]
  field_simp

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem right_measurable (G : Matrix (Fin 2) (Fin 2) F) : Measurable (right G) := by
  apply Measurable.of_eval
  intro i
  fin_cases i <;> simp [right,pivot] <;> fun_prop

theorem jac_measurable (G : Matrix (Fin 2) (Fin 2) F) (d : ℕ) : Measurable (jac G d) := by
  unfold jac pivot
  fun_prop

theorem density_measurable (d : ℕ) : Measurable (density (F:=F) d) := by
  unfold density den
  fun_prop

theorem domain_measurable (G : Matrix (Fin 2) (Fin 2) F) : MeasurableSet (domain G) := by
  apply IsOpen.measurableSet
  exact isOpen_ne_fun (by unfold pivot; fun_prop : Continuous (pivot G)) continuous_const

omit [BorelSpace F] [SecondCountableTopology F] in
theorem domain_ae (G : Matrix (Fin 2) (Fin 2) F) (hg : G.det≠0)
    (μ : Measure F) [SigmaFinite μ] [NullSingletonClass μ] :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin 3=>μ),x∈domain G := by
  filter_upwards [Measure.ae_eval_ne (fun _ : Fin 3=>μ) 2 (-G 1 1/G 0 1)] with x hx
  change x 2*G 0 1+G 1 1≠0
  intro h
  by_cases h01 : G 0 1=0
  · simp only [h01,mul_zero,zero_add] at h
    exact hg (by simp [Matrix.det_fin_two,h01,h])
  · exact hx ((eq_div_iff h01).mpr (eq_neg_of_add_eq_zero_left h))

theorem density_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (f : X→Y) (hf : Measurable f) (w : Y→ℝ≥0∞) (hw : Measurable w) :
    (μ.map f).withDensity w=Measure.map f (μ.withDensity (w ∘ f)) := by
  ext S hS
  rw [withDensity_apply _ hS,setLIntegral_map hS hw hf,Measure.map_apply hf hS,
    withDensity_apply _ (hS.preimage hf)]
  rfl

theorem right_map_density_of_jac (G H : Matrix (Fin 2) (Fin 2) F)
    (hg : G.det≠0) (hh : H.det≠0) (hi : G*H=1) (hi' : H*G=1)
    (d : ℕ) (μ : Measure F) [SigmaFinite μ] [NullSingletonClass μ]
    (h : let ν := Measure.pi (fun _ : Fin 3=>μ)
         Measure.map (right G) ((ν.restrict (domain G)).withDensity (jac G d))=
           ν.restrict (right G '' domain G)) :
    Measure.map (right G) ((Measure.pi (fun _ : Fin 3=>μ)).withDensity (density d))=
      (Measure.pi (fun _ : Fin 3=>μ)).withDensity (density d) := by
  let ν := Measure.pi (fun _ : Fin 3=>μ)
  have he (M : Matrix (Fin 2) (Fin 2) F) (hm : M.det≠0) : ν.restrict (domain M)=ν :=
    Measure.restrict_eq_self_of_ae_mem (domain_ae M hm μ)
  change Measure.map _ ((ν.restrict (domain G)).withDensity _)=ν.restrict _ at h
  rw [he G hg,right_image G H hi hi',he H hh] at h
  have hw : jac G d * (density d ∘ right G) =ᵐ[ν] density d :=
    (domain_ae G hg μ).mono (fun x hx=>jac_density G hg d x hx)
  have he' := density_map (ν.withDensity (jac G d)) (right G) (right_measurable G)
    (density d) (density_measurable d)
  rw [h,←withDensity_mul _ (jac_measurable G d)
    ((density_measurable d).comp (right_measurable G)),withDensity_congr_ae hw] at he'
  exact he'.symm

end

section
variable {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem right_cov (G H : Matrix (Fin 2) (Fin 2) F) (hi : G*H=1)
    (d : ℕ) (hd : ∀ L : (Fin 3→F)→L[F](Fin 3→F), |(L.restrictScalars ℝ).det|=‖L.det‖^d)
    (ν : Measure (Fin 3→F)) [ν.IsAddHaarMeasure] :
    Measure.map (right G) ((ν.restrict (domain G)).withDensity (jac G d))=
      ν.restrict (right G '' domain G) := by
  choose L hL hdet using fun x (hx : x∈domain G)=>right_derivative G x hx
  let D (x : Fin 3→F) := if hx : x∈domain G then (L x hx).restrictScalars ℝ else 0
  have hD (x : Fin 3→F) (hx : x∈domain G) :
      HasFDerivWithinAt (right G) (D x) (domain G) x := by
    simpa [D,hx] using ((hL x hx).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt (s:=domain G)
  have he : (fun x=>ENNReal.ofReal |(D x).det|) =ᵐ[ν.restrict (domain G)] jac G d := by
    filter_upwards [ae_restrict_mem (domain_measurable G)] with x hx
    simp only [D,dite_eq_left hx,hd,hdet x hx,jac]
  rw [←withDensity_congr_ae he]
  exact map_withDensity_abs_det_fderiv_eq_addHaar ν (domain_measurable G).nullMeasurableSet
    hD (right_injOn G H hi)

theorem right_map_density (g : GL (Fin 2) F)
    (d : ℕ) (hd : ∀ L : (Fin 3→F)→L[F](Fin 3→F), |(L.restrictScalars ℝ).det|=‖L.det‖^d)
    (μ : Measure F) [μ.IsAddHaarMeasure] :
    Measure.map (right g.val) ((Measure.pi (fun _ : Fin 3=>μ)).withDensity (density d))=
      (Measure.pi (fun _ : Fin 3=>μ)).withDensity (density d) := by
  apply right_map_density_of_jac g.val (g⁻¹).val g.det_ne_zero (g⁻¹).det_ne_zero g.val_inv g.inv_val
  exact right_cov _ _ g.val_inv d hd _

end

end SelmerRank.QuarticPGLChart
