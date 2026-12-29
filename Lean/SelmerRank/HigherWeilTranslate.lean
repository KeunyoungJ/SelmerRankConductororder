import SelmerRank.HigherWeilDomain
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Left and right invariance of the adelic matrix measure. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilFinite SelmerRank.CubicWeilArch SelmerRank.CubicWeilUnfold
open SelmerRank.QuarticArchChart SelmerRank.QuarticPoint SelmerRank.CubicPoint
open SelmerRank.HigherWeilClasses
open scoped Classical MatrixGroups NumberField ENNReal NNReal Topology

namespace SelmerRank.HigherWeilOrdinary
open PfaffianWeilLocal PfaffianWeilAdeles PfaffianWeilTorus WeilExtension
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar


section Transpose
variable {F : Type} [MeasurableSpace F]

def flat (G : Rows m F) (p : Fin m × Fin m) := G p.1 p.2

def flipRows (G : Rows m F) := fun i j => G j i

theorem flat_preserving (m : ℕ) (μ : Measure F) [SigmaFinite μ] :
    MeasurePreserving flat (rowsMeasure m μ) (Measure.pi (fun _ : Fin m × Fin m => μ)) := by
  have hm : Measurable (flat (m:=m) (F:=F)) := by unfold flat; fun_prop
  refine ⟨hm,(Measure.pi_eq ?_).symm⟩
  intro s hs
  have he : flat ⁻¹' (Set.pi univ s) =
      Set.pi univ (fun i => Set.pi univ (fun j => s (i,j))) := by
    ext G
    simp [Set.mem_pi,flat]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),he,Fintype.prod_prod_type]
  simp only [rowsMeasure,vecMeasure,Measure.pi_pi]

theorem flip_preserving (m : ℕ) (μ : Measure F) [SigmaFinite μ] :
    MeasurePreserving flipRows (rowsMeasure m μ) (rowsMeasure m μ) := by
  let rev := fun G : Rows m F => fun p : Fin m × Fin m => G p.2 p.1
  let unflat := fun x : Fin m × Fin m → F => fun i j => x (i,j)
  let ν := Measure.pi (fun _ : Fin m × Fin m => μ)
  have h : MeasurePreserving rev (rowsMeasure m μ) ν := by
    have hm : Measurable rev := by unfold rev; fun_prop
    refine ⟨hm,(Measure.pi_eq ?_).symm⟩
    intro s hs
    have he : rev ⁻¹' (Set.pi univ s) =
        Set.pi univ (fun i => Set.pi univ (fun j => s (j,i))) := by
      ext G
      simp [Set.mem_pi,rev]
      exact forall_comm
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),he,Fintype.prod_prod_type,Finset.prod_comm]
    simp only [rowsMeasure,vecMeasure,Measure.pi_pi]
  have hu : Measurable unflat := by unfold unflat; fun_prop
  have h' : MeasurePreserving unflat ν (rowsMeasure m μ) := by
    refine ⟨hu,?_⟩
    unfold ν
    rw [←(flat_preserving m μ).map_eq,Measure.map_map hu (flat_preserving m μ).measurable,
      show unflat ∘ flat = id by rfl,Measure.map_id]
  exact h'.comp h

end Transpose

omit [NumberField K] in
theorem flip_gauge (v : InfinitePlace K) :
    MeasurePreserving flipRows (gauge m v.mult (mixedPlaceVolume v))
      (gauge m v.mult (mixedPlaceVolume v)) := by
  have hp := flip_preserving m (mixedPlaceVolume v)
  have hm := density_measurable (F:=v.Completion) m v.mult
  refine ⟨hp.measurable,?_⟩
  ext S hS
  rw [CubicWeilArch.gauge,Measure.map_apply hp.measurable hS,withDensity_apply _ (hp.measurable hS),
    withDensity_apply _ hS,←hp.setLIntegral_comp_preimage hS hm]
  apply lintegral_congr
  intro G
  rw [density,density,show Matrix.of (flipRows G) = (Matrix.of G)ᵀ from rfl,Matrix.det_transpose]

omit [NumberField K] in
theorem leftAt_preserving (v : InfinitePlace K) (g : GL (Fin m) v.Completion) :
    MeasurePreserving (fun G : Rows m v.Completion => fun i j => (g.val * Matrix.of G) i j)
      (gauge m v.mult (mixedPlaceVolume v)) (gauge m v.mult (mixedPlaceVolume v)) := by
  let t := GeneralLinearGroup.mk'' (g.valᵀ) (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr g.det_ne_zero)
  have h := (flip_gauge v).comp ((rightAt_preserving v t).comp (flip_gauge v))
  convert h using 1
  funext x i j
  change (g.val * Matrix.of x) i j = ((Matrix.of x)ᵀ * g.valᵀ) j i
  rw [←Matrix.transpose_mul]
  rfl

theorem arch_right (x : Infinite K m) :
    MeasurePreserving (fun G : Arch m K => fun v i j => (Matrix.of (G v) * (x v).val) i j) (archGauge K m) (archGauge K m) := by
  let (v : InfinitePlace K) : SigmaFinite (gauge m v.mult (mixedPlaceVolume v)) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  exact measurePreserving_pi _ _ (f:=fun v => rightAt v (x v)) (fun v => rightAt_preserving v _)

theorem arch_left (x : Infinite K m) :
    MeasurePreserving (fun G : Arch m K => fun v i j => ((x v).val * Matrix.of (G v)) i j)
      (archGauge K m) (archGauge K m) := by
  let (v : InfinitePlace K) : SigmaFinite (gauge m v.mult (mixedPlaceVolume v)) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  exact measurePreserving_pi _ _ (f:=fun v (G : Rows m v.Completion) i j => ((x v).val * Matrix.of G) i j)
    (fun v => leftAt_preserving v _)

abbrev leftHaar (K : Type) [Field K] [NumberField K] (m : ℕ) := Measure.haarMeasure (finiteCompact K m)

theorem leftHaar_modular (x : OrdinaryF K m) :
    Measure.map (· * x) (leftHaar K m) = Measure.modularCharacter x • leftHaar K m := by
  let : SigmaFinite (leftHaar K m) := by
    have he : leftHaar K m = (finiteHaar K m).inv := by rw [finiteHaar,Measure.inv_inv]
    rw [he]
    infer_instance
  exact Measure.map_right_mul_eq_modularCharacterFun_smul _ _

theorem modular_one (x : OrdinaryF K m)
    (h : leftHaar K m ((fun y => y*x) ⁻¹' (ordinaryU K m : Set (OrdinaryF K m))) = 1) :
    Measure.modularCharacter x = 1 := by
  have hu : leftHaar K m (ordinaryU K m : Set (OrdinaryF K m)) = 1 :=
    Measure.haarMeasure_self (K₀:=finiteCompact K m)
  rw [←Measure.map_apply (measurable_mul_const x) (ordinaryU_open K m).measurableSet,
    leftHaar_modular,Measure.smul_apply,hu] at h
  simpa using h

theorem modular_integral {x : OrdinaryF K m} (hx : x ∈ ordinaryU K m) :
    Measure.modularCharacter x = 1 := by
  apply modular_one
  have he : (fun y => y*x) ⁻¹' (ordinaryU K m : Set (OrdinaryF K m)) = ordinaryU K m :=
    Set.ext fun _ => (ordinaryU K m).mul_mem_cancel_right hx
  rw [he]
  exact Measure.haarMeasure_self (K₀:=finiteCompact K m)

theorem modular_central (x : OrdinaryF K m) (hx : ∀ y, y*x = x*y) :
    Measure.modularCharacter x = 1 := by
  apply modular_one
  rw [show (fun y => y*x) = (fun y => x*y) by funext; exact hx _,
    (measurePreserving_mul_left (leftHaar K m) x).measure_preimage
      (ordinaryU_open K m).measurableSet.nullMeasurableSet]
  exact Measure.haarMeasure_self (K₀:=finiteCompact K m)

def diagF (K : Type) [Field K] [NumberField K] (m : ℕ) :
    (Fin m → TorusF K) →* OrdinaryF K m where
  toFun t := RestrictedProduct.mk (fun v => diag (fun i => t i v)) (by
    filter_upwards [eventually_all.mpr (fun i => (t i).2)] with v hv
    refine (mem_ordinary v _).mpr ?_
    constructor
    · intro i j
      rw [diag_val,Matrix.diagonal_apply]
      split
      · exact le_of_eq ((mem_unit v _).mp (hv i))
      · simp
    · rw [diag_val,Matrix.det_diagonal,map_prod]
      exact Finset.prod_eq_one fun i _ => (mem_unit v _).mp (hv i))
  map_one' := RestrictedProduct.ext _ _ fun _ => CubicWeilFinite.diag_one
  map_mul' a b := RestrictedProduct.ext _ _ fun v => by
    apply Units.ext
    change (diag (fun i => a i v * b i v)).val =
      (diag (fun i => a i v) * diag (fun i => b i v)).val
    rw [Units.val_mul,diag_val,diag_val,diag_val,Matrix.diagonal_mul_diagonal]
    rfl

def perm (σ : Equiv.Perm (Fin m)) (F : Type) [Field F] : GL (Fin m) F :=
  ⟨σ.permMatrix F,(σ⁻¹).permMatrix F,
    by rw [←Matrix.permMatrix_mul,inv_mul_cancel]; simp,
    by rw [←Matrix.permMatrix_mul,mul_inv_cancel]; simp⟩

theorem perm_diag (σ : Equiv.Perm (Fin m)) (t : Fin m → TorusF K) :
    (δOrdinary K m (perm σ K)).2 * diagF K m t =
      diagF K m (t ∘ σ) * (δOrdinary K m (perm σ K)).2 := by
  refine RestrictedProduct.ext _ _ fun v => Units.ext ?_
  change (GeneralLinearGroup.map (algebraMap K (LocalField v)) (perm σ K) *
    diag (fun i => t i v)).val =
    (diag (fun i => t (σ i) v) * GeneralLinearGroup.map (algebraMap K (LocalField v)) (perm σ K)).val
  ext i j
  rw [Units.val_mul,Units.val_mul,diag_val,diag_val,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : σ i = j
  · subst j
    exact mul_comm _ _
  · simp [GeneralLinearGroup.map_apply,perm,Equiv.Perm.permMatrix,h]

theorem modular_diag (hm : 0 < m) (t : Fin m → TorusF K) :
    Measure.modularCharacter (diagF K m t) = 1 := by
  let : NeZero m := ⟨hm.ne'⟩
  have he (σ : Equiv.Perm (Fin m)) :
      Measure.modularCharacter (diagF K m (t ∘ σ)) = Measure.modularCharacter (diagF K m t) := by
    have h := congrArg Measure.modularCharacter (perm_diag σ t)
    rw [map_mul,map_mul,mul_comm] at h
    exact (mul_right_cancel₀ (Measure.modularCharacterFun_pos _).ne' h).symm
  have hp : (∏ i : Fin m, t ∘ Equiv.addRight i) = fun _ => ∏ i, t i := by
    funext j
    rw [Finset.prod_apply]
    exact Equiv.prod_comp (Equiv.addLeft j) t
  have hc : Measure.modularCharacter (diagF K m (fun _ => ∏ i, t i)) = 1 := by
    apply modular_central
    intro y
    refine RestrictedProduct.ext _ _ fun v => Units.ext ?_
    change ((y v) * diag (fun _ : Fin m => (∏ i, t i) v)).val =
      (diag (fun _ : Fin m => (∏ i, t i) v) * y v).val
    ext a b
    rw [Units.val_mul,Units.val_mul,diag_val,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]
  rw [←hp,←MonoidHom.comp_apply,map_prod] at hc
  simp only [MonoidHom.comp_apply,he,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hc
  exact (pow_eq_one_iff_of_nonneg zero_le hm.ne').mp hc

theorem finite_cartan (hm : 0 < m) (x : OrdinaryF K m) :
    ∃ u ∈ ordinaryU K m, ∃ t : Fin m → TorusF K, ∃ w ∈ ordinaryU K m, x = u * diagF K m t * w := by
  cases m with
  | zero => exact (lt_irrefl _ hm).elim
  | succ n =>
    have h (v : FinitePrime K) :
        ∃ (u : GL (Fin (n+1)) (LocalField v)) (t : Fin (n+1) → (LocalField v)ˣ)
          (w : GL (Fin (n+1)) (LocalField v)),
        u ∈ ordinary v (n+1) ∧ w ∈ ordinary v (n+1) ∧ (x v ∈ ordinary v (n+1) → t = 1) ∧
          x v = u * diag t * w := by
      by_cases hx : x v ∈ ordinary v (n+1)
      · exact ⟨x v,1,1,hx,(ordinary v _).one_mem,fun _ => rfl,by
          rw [HigherWeilReduction.diag_pi_one,mul_one,mul_one]⟩
      obtain ⟨p,_,U,V,hU,hV,he⟩ := localMatrix_integer_cartan v (x v).val (x v).det_ne_zero
      let u := GeneralLinearGroup.mk'' U (isUnit_iff_ne_zero.mpr (localGL_det_ne_zero v hU))
      let w := GeneralLinearGroup.mk'' V (isUnit_iff_ne_zero.mpr (localGL_det_ne_zero v hV))
      let t (i) := Units.mk0 (localUniformizerIntPow v (p i)) (localUniformizerIntPow_ne_zero v _)
      exact ⟨u,t,w,(mem_ordinary v _).mpr hU,(mem_ordinary v _).mpr hV,
        fun h => (hx h).elim,Units.ext he⟩
    choose u t w hu hw ht he using h
    let s (i : Fin (n+1)) : TorusF K :=
      RestrictedProduct.mk (fun v => t v i) (x.2.mono fun v hv => by
        simp only [ht v hv,Pi.one_apply]
        exact (PfaffianWeilLocal.unit v).one_mem)
    exact ⟨RestrictedProduct.mk u (Eventually.of_forall hu),hu,s,
      RestrictedProduct.mk w (Eventually.of_forall hw),hw,RestrictedProduct.ext _ _ he⟩

theorem modular_eq_one (hm : 0 < m) (x : OrdinaryF K m) :
    Measure.modularCharacter x = 1 := by
  obtain ⟨u,hu,t,w,hw,rfl⟩ := finite_cartan hm x
  rw [map_mul,map_mul,modular_integral hu,modular_diag hm,modular_integral hw,mul_one,one_mul]

theorem finiteHaar_left (hm : 0 < m) (x : OrdinaryF K m) :
    MeasurePreserving (fun y => x*y) (finiteHaar K m) (finiteHaar K m) := by
  refine ⟨measurable_const_mul _,?_⟩
  change Measure.map _ ((leftHaar K m).map Inv.inv) = (leftHaar K m).map Inv.inv
  rw [Measure.map_map (measurable_const_mul _) measurable_inv,
    show (x * ·) ∘ Inv.inv = Inv.inv ∘ (· * x⁻¹) by funext y; simp [Function.comp_apply],
    ←Measure.map_map measurable_inv (measurable_mul_const _),leftHaar_modular,
    modular_eq_one hm,one_smul]

theorem arch_measure_left (hm : 0 < m) (g : Infinite K m) :
    MeasurePreserving (fun x => g*x) (archMeasure K m) (archMeasure K m) := by
  have hp : MeasurePreserving lift (archGauge K m) (archMeasure K m) := ⟨lift_measurable,rfl⟩
  have h := hp.comp ((arch_left g).comp (rows_preserving hm))
  convert h using 1
  funext x
  exact (lift_rows (g*x)).symm

theorem arch_measure_right (hm : 0 < m) (g : Infinite K m) :
    MeasurePreserving (fun x => x*g) (archMeasure K m) (archMeasure K m) := by
  have hp : MeasurePreserving lift (archGauge K m) (archMeasure K m) := ⟨lift_measurable,rfl⟩
  have h := hp.comp ((arch_right g).comp (rows_preserving hm))
  convert h using 1
  funext x
  exact (lift_rows (x*g)).symm

theorem measure_left (hm : 0 < m) (g : Ordinary K m) :
    MeasurePreserving (fun x => g*x) (measure K m) (measure K m) :=
  (arch_measure_left hm g.1).prod (finiteHaar_left hm g.2)

theorem measure_right (hm : 0 < m) (g : Ordinary K m) :
    MeasurePreserving (fun x => x*g) (measure K m) (measure K m) :=
  (arch_measure_right hm g.1).prod (measurePreserving_mul_right _ g.2)

end SelmerRank.HigherWeilOrdinary
