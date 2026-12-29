import SelmerRank.QuarticArchOrbitUnfolding
import SelmerRank.QuarticProjectiveTrace
import Mathlib.Analysis.Normed.Field.ProperSpace

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option Elab.async false
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace MeasureTheory Set
open scoped Classical MatrixGroups NumberField Topology Pointwise ENNReal

namespace SelmerRank

section Place
variable {F : Type} [NormedField F]

def quarticArchWindowMatrix (x : Fin 3→F) : Matrix (Fin 2) (Fin 2) F :=
  !![1+x 0,x 1;x 2,1-x 0]

def quarticArchWindowBox (F : Type) [NormedField F] : Set (Fin 3→F) :=
  Metric.closedBall 0 (1/4)

theorem quarticArchWindowBox_iff (x : Fin 3→F) :
    x∈quarticArchWindowBox F ↔ ∀ i,‖x i‖≤1/4 := by
  rw [quarticArchWindowBox,Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]

theorem quarticArchWindowBox_neg {x : Fin 3→F} (h : x∈quarticArchWindowBox F) :
    -x∈quarticArchWindowBox F := by
  simpa only [quarticArchWindowBox,Metric.mem_closedBall,dist_zero_right,norm_neg] using h

theorem quarticArchWindowBox_norm_mul (x y : quarticArchWindowBox F) (i j : Fin 3) :
    ‖x.val i*y.val j‖≤1/16 := by
  rw [norm_mul]
  exact (mul_le_mul ((quarticArchWindowBox_iff _).mp x.property i)
    ((quarticArchWindowBox_iff _).mp y.property j) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem quarticArchWindowMatrix_det (x : quarticArchWindowBox F) :
    (quarticArchWindowMatrix x.val).det≠0 := by
  intro h
  rw [quarticArchWindowMatrix,Matrix.det_fin_two_of] at h
  have he : (1:F)=x.val 0*x.val 0+x.val 1*x.val 2 := by linear_combination h
  have hle := (norm_add_le _ _).trans (add_le_add (quarticArchWindowBox_norm_mul x x 0 0)
    (quarticArchWindowBox_norm_mul x x 1 2))
  rw [←he,norm_one] at hle
  norm_num at hle

theorem quarticArchWindowMatrix_trace (x : Fin 3→F) : (quarticArchWindowMatrix x).trace=2 := by
  simp [quarticArchWindowMatrix,Matrix.trace_fin_two]
  ring

theorem quarticArchWindowMatrix_adjugate (x : Fin 3→F) :
    (quarticArchWindowMatrix x).adjugate=quarticArchWindowMatrix (-x) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [quarticArchWindowMatrix,Matrix.adjugate_fin_two,sub_eq_add_neg]

theorem quarticArchWindowMatrix_relative_trace (h2 : ‖(2:F)‖=2)
    (x y : quarticArchWindowBox F) :
    (quarticArchWindowMatrix x.val*(quarticArchWindowMatrix y.val).adjugate).trace≠0 := by
  intro h
  rw [quarticArchWindowMatrix_adjugate] at h
  simp only [quarticArchWindowMatrix,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] at h
  simp at h
  have he : (2:F)=(x.val 0*y.val 0+x.val 0*y.val 0)+(x.val 1*y.val 2+x.val 2*y.val 1) := by
    linear_combination h
  have h₁ := (norm_add_le _ _).trans (add_le_add (quarticArchWindowBox_norm_mul x y 0 0)
    (quarticArchWindowBox_norm_mul x y 0 0))
  have h₂ := (norm_add_le _ _).trans (add_le_add (quarticArchWindowBox_norm_mul x y 1 2)
    (quarticArchWindowBox_norm_mul x y 2 1))
  have hle := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [←he,h2] at hle
  norm_num at hle

def quarticArchWindowGL (x : quarticArchWindowBox F) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero _ (quarticArchWindowMatrix_det x)

theorem quarticArchWindowGL_continuous : Continuous (quarticArchWindowGL (F:=F)) := by
  have hc : Continuous (fun x : quarticArchWindowBox F=>quarticArchWindowMatrix x.val) := by
    have he (i : Fin 3) : Continuous (fun x : quarticArchWindowBox F=>x.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j
    · exact continuous_const.add (he 0)
    · exact he 1
    · exact he 2
    · exact continuous_const.sub (he 0)
  apply Units.continuous_iff.mpr
  refine ⟨hc,?_⟩
  simp_rw [GeneralLinearGroup.coe_inv,Matrix.inv_def,Ring.inverse_eq_inv]
  exact (hc.matrix_det.inv₀ quarticArchWindowMatrix_det).smul hc.matrix_adjugate

def quarticArchWindowPoint (x : quarticArchWindowBox F) : (PGL(Fin 2,F))ᵐᵒᵖ :=
  op (ProjGenLinGroup.mk (quarticArchWindowGL x))

theorem quarticArchWindowPoint_continuous : Continuous (quarticArchWindowPoint (F:=F)) :=
  MulOpposite.opHomeomorph.continuous.comp (projectiveGL_mk_continuous.comp quarticArchWindowGL_continuous)

theorem quarticArchWindowPoint_neg (x : quarticArchWindowBox F) :
    quarticArchWindowPoint ⟨-x.val,quarticArchWindowBox_neg x.property⟩=(quarticArchWindowPoint x)⁻¹ := by
  unfold quarticArchWindowPoint
  rw [←op_inv,←map_inv]
  apply congrArg op
  apply Eq.symm
  apply QuarticPoint.projective_mk_eq_of_smul (inv_ne_zero (quarticArchWindowMatrix_det x))
  rw [GeneralLinearGroup.coe_inv,Matrix.inv_def,Ring.inverse_eq_inv]
  exact congrArg ((quarticArchWindowMatrix x.val).det⁻¹ • ·) (quarticArchWindowMatrix_adjugate _)

def quarticArchWindowPlace (F : Type) [NormedField F] : Set (PGL(Fin 2,F))ᵐᵒᵖ :=
  Set.range (quarticArchWindowPoint (F:=F))

theorem quarticArchWindowPlace_isCompact [ProperSpace F] :
    IsCompact (quarticArchWindowPlace F) := by
  let : CompactSpace (quarticArchWindowBox F) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact isCompact_range quarticArchWindowPoint_continuous

theorem quarticArchWindowPlace_inv {g : (PGL(Fin 2,F))ᵐᵒᵖ} (hg : g∈quarticArchWindowPlace F) :
    g⁻¹∈quarticArchWindowPlace F := by
  obtain ⟨x,rfl⟩ := hg
  exact ⟨_,quarticArchWindowPoint_neg x⟩

theorem quarticArchWindowGL_relative_trace (h2 : ‖(2:F)‖=2)
    (x y : quarticArchWindowBox F) : (quarticArchWindowGL x*(quarticArchWindowGL y)⁻¹).val.trace≠0 := by
  change ((quarticArchWindowGL x).val*(↑(quarticArchWindowGL y)⁻¹ : Matrix (Fin 2) (Fin 2) F)).trace≠0
  rw [GeneralLinearGroup.coe_inv,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.mul_smul,Matrix.trace_smul,
    smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero (quarticArchWindowMatrix_det y))
    (quarticArchWindowMatrix_relative_trace h2 x y)

variable [CharZero F]

theorem quarticArchWindowPlace_injOn (h2 : ‖(2:F)‖=2)
    (f : BinaryQuartic F) (hf : f.nonsingular) :
    Set.InjOn (fun g : (PGL(Fin 2,F))ᵐᵒᵖ=>g • f) (quarticArchWindowPlace F) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  let a := quarticArchWindowGL x*(quarticArchWindowGL y)⁻¹
  have hr : op (ProjGenLinGroup.mk a)=(quarticArchWindowPoint y)⁻¹*quarticArchWindowPoint x := by
    unfold a quarticArchWindowPoint
    rw [map_mul,map_inv,op_mul,op_inv]
  let s : MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ f := ⟨op (ProjGenLinGroup.mk a),by
    change op (ProjGenLinGroup.mk a) • f=f
    change quarticArchWindowPoint x • f=quarticArchWindowPoint y • f at h
    rw [hr,mul_smul,h,inv_smul_smul]⟩
  have hs : (ProjGenLinGroup.mk a)^2=1 := by
    rw [pow_two]
    exact congrArg (fun q : MulAction.stabilizer (PGL(Fin 2,F))ᵐᵒᵖ f=>q.val.unop)
      (quarticProjectiveStabilizer_sq_one f hf s)
  have ha := projectiveGL_eq_one_of_trace_sq_one a (quarticArchWindowGL_relative_trace h2 x y) hs
  rw [ha,op_one] at hr
  exact (inv_mul_eq_one.mp hr.symm).symm

def quarticArchWindowCoordinates (g : GL (Fin 2) F) : Fin 3→F :=
  ![(g 0 0-g 1 1)/g.val.trace,2*g 0 1/g.val.trace,2*g 1 0/g.val.trace]

omit [CharZero F] in
theorem quarticArchWindowCoordinates_matrix (g : GL (Fin 2) F) (ht : g.val.trace≠0) :
    quarticArchWindowMatrix (quarticArchWindowCoordinates g)=(2/g.val.trace) • g.val := by
  rw [Matrix.trace_fin_two] at ht
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [quarticArchWindowMatrix,quarticArchWindowCoordinates,Matrix.trace_fin_two] <;>
      field_simp <;> ring

theorem quarticArchWindowPoint_coordinates (x : quarticArchWindowBox F) (g : GL (Fin 2) F)
    (he : quarticArchWindowPoint x=op (ProjGenLinGroup.mk g)) :
    g.val.trace≠0 ∧ quarticArchWindowCoordinates g=x.val := by
  obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp (op_injective he)
  have hg : g.val=(u:F) • quarticArchWindowMatrix x.val := by
    apply Matrix.ext
    intro i j
    rw [←hu,generalLinear_right_scalar_entry]
    rfl
  have ht : g.val.trace=(u:F)*2 := by
    rw [hg,Matrix.trace_smul,quarticArchWindowMatrix_trace,smul_eq_mul]
  refine ⟨ht.trans_ne (mul_ne_zero u.ne_zero two_ne_zero),?_⟩
  funext i
  fin_cases i <;> simp [quarticArchWindowCoordinates,hg,quarticArchWindowMatrix] <;>
    field_simp <;> ring

theorem quarticArchWindowPoint_injective : Function.Injective (quarticArchWindowPoint (F:=F)) := by
  intro x y h
  apply Subtype.ext
  exact (quarticArchWindowPoint_coordinates x (quarticArchWindowGL y) h).2.symm.trans
    (quarticArchWindowPoint_coordinates y _ rfl).2

theorem quarticArchWindowPlace_mem_iff (g : GL (Fin 2) F) :
    op (ProjGenLinGroup.mk g)∈quarticArchWindowPlace F ↔
      g.val.trace≠0 ∧ quarticArchWindowCoordinates g∈quarticArchWindowBox F := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨ht,he⟩ := quarticArchWindowPoint_coordinates x g hx
    exact ⟨ht,he.symm ▸ x.property⟩
  · rintro ⟨ht,hc⟩
    refine ⟨⟨_,hc⟩,?_⟩
    apply congrArg op
    exact QuarticPoint.projective_mk_eq_of_smul (div_ne_zero two_ne_zero ht)
      (quarticArchWindowCoordinates_matrix g ht)

theorem quarticArchWindowPlace_inequalities (g : GL (Fin 2) F) :
    op (ProjGenLinGroup.mk g)∈quarticArchWindowPlace F ↔
      g.val.trace≠0 ∧ ‖g 0 0-g 1 1‖≤(1/4)*‖g.val.trace‖ ∧
      ‖2*g 0 1‖≤(1/4)*‖g.val.trace‖ ∧ ‖2*g 1 0‖≤(1/4)*‖g.val.trace‖ := by
  rw [quarticArchWindowPlace_mem_iff,quarticArchWindowBox_iff]
  apply and_congr_right
  intro ht
  have ht' := norm_pos_iff.mpr ht
  simp [Fin.forall_fin_succ,quarticArchWindowCoordinates,norm_div,div_le_iff₀ ht']

theorem quarticArchWindowPlace_mem_nhds :
    quarticArchWindowPlace F∈𝓝 (1 : (PGL(Fin 2,F))ᵐᵒᵖ) := by
  let p : GL (Fin 2) F→(PGL(Fin 2,F))ᵐᵒᵖ := fun g=>op (ProjGenLinGroup.mk g)
  have hp : IsOpenMap p := MulOpposite.opHomeomorph.isOpenMap.comp projectiveGL_mk_isOpenMap
  let V := {g : GL (Fin 2) F | g.val.trace≠0 ∧ ‖g 0 0-g 1 1‖<(1/4)*‖g.val.trace‖ ∧
      ‖2*g 0 1‖<(1/4)*‖g.val.trace‖ ∧ ‖2*g 1 0‖<(1/4)*‖g.val.trace‖}
  have hv' : Continuous (fun g : GL (Fin 2) F=>g.val) := Units.continuous_val
  have hc (i j : Fin 2) : Continuous (fun g : GL (Fin 2) F=>g i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hv')
  have ht : Continuous (fun g : GL (Fin 2) F=>g.val.trace) := by
    simp only [Matrix.trace_fin_two]
    exact (hc 0 0).add (hc 1 1)
  have hq : Continuous (fun g : GL (Fin 2) F=>(1/4:ℝ)*‖g.val.trace‖) :=
    continuous_const.mul ht.norm
  have ho : IsOpen V :=
    (isOpen_ne_fun ht continuous_const).inter
      ((isOpen_lt ((hc 0 0).sub (hc 1 1)).norm hq).inter
        ((isOpen_lt (continuous_const.mul (hc 0 1)).norm hq).inter
          (isOpen_lt (continuous_const.mul (hc 1 0)).norm hq)))
  have h1 : (1 : GL (Fin 2) F)∈V := by
    simp [V,Matrix.trace_fin_two,one_add_one_eq_two]
  have hv := hp.image_mem_nhds (ho.mem_nhds h1)
  have hp1 : p 1=1 := by simp [p]
  rw [hp1] at hv
  apply Filter.mem_of_superset hv
  rintro _ ⟨g,⟨ht',ha,hb,hc'⟩,rfl⟩
  exact (quarticArchWindowPlace_inequalities g).mpr ⟨ht',ha.le,hb.le,hc'.le⟩

end Place

variable {K : Type} [Field K] [NumberField K]

local instance quarticArchWindow_charZero (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

omit [NumberField K] in
theorem quarticArchWindow_norm_two (v : InfinitePlace K) : ‖(2:v.Completion)‖=2 := by
  rw [←(Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _),map_ofNat]
  exact Complex.norm_two

local instance quarticArchWindow_properSpace (v : InfinitePlace K) : ProperSpace v.Completion := by
  let : NontriviallyNormedField v.Completion := {
    toNormedField := inferInstance
    non_trivial := ⟨2,by rw [quarticArchWindow_norm_two]; norm_num⟩ }
  exact ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _

def quarticArchSmallWindow (K : Type) [Field K] [NumberField K] : Set (QuarticArchGroup K) :=
  Set.pi Set.univ (fun v : InfinitePlace K=>quarticArchWindowPlace v.Completion)

theorem quarticArchSmallWindow_compact : IsCompact (quarticArchSmallWindow K) :=
  isCompact_univ_pi fun _=>quarticArchWindowPlace_isCompact

theorem quarticArchSmallWindow_mem_nhds : quarticArchSmallWindow K∈𝓝 (1 : QuarticArchGroup K) :=
  set_pi_mem_nhds Set.finite_univ (fun _ _=>quarticArchWindowPlace_mem_nhds)

theorem quarticArchSmallWindow_inv : (quarticArchSmallWindow K)⁻¹=quarticArchSmallWindow K := by
  have hi (g : QuarticArchGroup K) (hg : g∈quarticArchSmallWindow K) :
      g⁻¹∈quarticArchSmallWindow K := fun v hv=>quarticArchWindowPlace_inv (hg v hv)
  ext g
  exact ⟨fun h=>inv_inv g ▸ hi g⁻¹ h,hi g⟩

theorem quarticArchSmallWindow_haar :
    quarticArchHaarMeasure K (quarticArchSmallWindow K)≠0 ∧
    quarticArchHaarMeasure K (quarticArchSmallWindow K)≠⊤ :=
  ⟨(Measure.measure_pos_of_mem_nhds (quarticArchHaarMeasure K) quarticArchSmallWindow_mem_nhds).ne',
    quarticArchSmallWindow_compact.measure_lt_top.ne⟩

theorem quarticArchSmallWindow_injOn (r : QuarticArchSpace K) (hr : ∀ v,(r v).nonsingular) :
    Set.InjOn (fun g : QuarticArchGroup K=>g • r) (quarticArchSmallWindow K) := by
  intro g hg h hh he
  funext v
  exact quarticArchWindowPlace_injOn (quarticArchWindow_norm_two v) (r v) (hr v)
    (hg v trivial) (hh v trivial) (congrFun he v)

theorem quarticArchHaarWindow_injective_exists :
    ∃ W : Set (QuarticArchGroup K),IsCompact W ∧ W∈𝓝 1 ∧ W⁻¹=W ∧
      quarticArchHaarMeasure K W≠0 ∧ quarticArchHaarMeasure K W≠⊤ ∧
      ∀ r : QuarticArchSpace K,(∀ v,(r v).nonsingular)→
        Set.InjOn (fun g : QuarticArchGroup K=>g • r) W :=
  ⟨quarticArchSmallWindow K,quarticArchSmallWindow_compact,quarticArchSmallWindow_mem_nhds,
    quarticArchSmallWindow_inv,quarticArchSmallWindow_haar.1,quarticArchSmallWindow_haar.2,
    quarticArchSmallWindow_injOn⟩

abbrev QuarticArchWindowParameters (K : Type) [Field K] [NumberField K] :=
  ∀ v : InfinitePlace K,quarticArchWindowBox v.Completion

def quarticArchWindowChart (x : QuarticArchWindowParameters K) : QuarticArchGroup K :=
  fun v=>quarticArchWindowPoint (x v)

theorem quarticArchWindowChart_range :
    Set.range (quarticArchWindowChart (K:=K))=quarticArchSmallWindow K := by
  ext g
  constructor
  · rintro ⟨x,rfl⟩ v _
    exact ⟨x v,rfl⟩
  · intro hg
    choose x hx using fun v=>hg v trivial
    exact ⟨x,funext hx⟩

theorem quarticArchWindowChart_continuous : Continuous (quarticArchWindowChart (K:=K)) :=
  continuous_pi fun v=>quarticArchWindowPoint_continuous.comp (continuous_apply v)

theorem quarticArchWindowChart_injective : Function.Injective (quarticArchWindowChart (K:=K)) := by
  intro x y h
  funext v
  exact quarticArchWindowPoint_injective (congrFun h v)

def quarticArchWindowHomeomorph : QuarticArchWindowParameters K ≃ₜ quarticArchSmallWindow K := by
  let e (x : QuarticArchWindowParameters K) : quarticArchSmallWindow K :=
    ⟨quarticArchWindowChart x,fun v _=>⟨x v,rfl⟩⟩
  have hi : Function.Injective e := fun _ _ h=>quarticArchWindowChart_injective (congrArg Subtype.val h)
  have hs : Function.Surjective e := by
    rintro ⟨g,hg⟩
    rw [←quarticArchWindowChart_range] at hg
    obtain ⟨x,hx⟩ := hg
    exact ⟨x,Subtype.ext hx⟩
  let (v : InfinitePlace K) : CompactSpace (quarticArchWindowBox v.Completion) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc : Continuous e := quarticArchWindowChart_continuous.subtype_mk _
  exact hc.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective e ⟨hi,hs⟩)

theorem quarticArchWindowChart_action (x : QuarticArchWindowParameters K) (r : QuarticArchSpace K)
    (v : InfinitePlace K) :
    (quarticArchWindowChart x • r) v=(r v).transform (quarticArchWindowMatrix (x v).val) :=
  quarticProjective_smul_mk (r v) (quarticArchWindowGL (x v))

def quarticArchSmallWindowOrbit (r : QuarticArchSpace K) : Set (QuarticArchSpace K) :=
  (fun g : QuarticArchGroup K=>g • r) '' quarticArchSmallWindow K

theorem quarticArchSmallWindow_multiplicity (r f : QuarticArchSpace K) (hr : ∀ v,(r v).nonsingular)
    (g : QuarticArchGroup K) :
    windowMultiplicity r f g (quarticArchSmallWindow K)=
      (quarticArchSmallWindowOrbit r).indicator (fun _=>(1:ℝ≥0∞)) (g⁻¹ • f) := by
  let S := {h : QuarticArchGroup K // h∈quarticArchSmallWindow K ∧ f=g • (h • r)}
  change (Nat.card S : ℝ≥0∞)=_
  by_cases h : g⁻¹ • f∈quarticArchSmallWindowOrbit r
  · rw [Set.indicator_of_mem h]
    obtain ⟨u,hu,he⟩ := h
    have hn : Nonempty S := ⟨⟨u,hu,by
      change u • r=g⁻¹ • f at he
      rw [he,smul_inv_smul]⟩⟩
    have hs : Subsingleton S := by
      constructor
      intro x y
      apply Subtype.ext
      apply quarticArchSmallWindow_injOn r hr x.property.1 y.property.1
      exact (MulAction.injective g) (x.property.2.symm.trans y.property.2)
    rw [Nat.card_eq_one_iff_unique.mpr ⟨hs,hn⟩,Nat.cast_one]
  · rw [Set.indicator_of_notMem h]
    let : IsEmpty S := ⟨fun x=>h ⟨x.val,x.property.1,by
      change x.val • r=g⁻¹ • f
      exact (inv_smul_smul g _).symm.trans (congrArg (g⁻¹ • ·) x.property.2.symm)⟩⟩
    rw [Nat.card_of_isEmpty,Nat.cast_zero]

theorem quarticArchSmallWindow_weight (r f : QuarticArchSpace K) (hr : ∀ v,(r v).nonsingular)
    (g : QuarticArchGroup K) :
    quarticArchWindowWeight r f g (quarticArchSmallWindow K)=
      (Nat.card (MulAction.stabilizer (QuarticArchGroup K) r):ℝ≥0∞)⁻¹*
        (quarticArchSmallWindowOrbit r).indicator (fun _=>(1:ℝ≥0∞)) (g⁻¹ • f) := by
  rw [quarticArchWindowWeight,quarticArchSmallWindow_multiplicity r f hr]

def quarticArchWindowEquation {F : Type} [Field F] (r f : BinaryQuartic F) (x : Fin 3→F) : Prop :=
  f.scaleCoeffs ((1-x 0^2-x 1*x 2)^2)=r.substitute (1+x 0) (x 1) (x 2) (1-x 0)

theorem quarticArchWindowEquation_iff {F : Type} [NormedField F] (r f : BinaryQuartic F)
    (x : quarticArchWindowBox F) :
    quarticArchWindowEquation r f x.val ↔ f=r.transform (quarticArchWindowMatrix x.val) := by
  let M := quarticArchWindowMatrix x.val
  have hd : M.det=1-x.val 0^2-x.val 1*x.val 2 := by
    rw [show M=quarticArchWindowMatrix x.val from rfl,quarticArchWindowMatrix,Matrix.det_fin_two_of]
    ring
  have hn : M.det≠0 := quarticArchWindowMatrix_det x
  rw [quarticArchWindowEquation,←hd]
  change f.scaleCoeffs (M.det^2)=r.substitute (M 0 0) (M 0 1) (M 1 0) (M 1 1) ↔ f=r.transform M
  rw [BinaryQuartic.transform]
  constructor
  · intro h
    rw [←h,BinaryQuartic.scaleCoeffs_mul,←mul_pow,inv_mul_cancel₀ hn,one_pow,BinaryQuartic.scaleCoeffs_one]
  · intro h
    rw [h,BinaryQuartic.scaleCoeffs_mul,←mul_pow,mul_inv_cancel₀ hn,one_pow,BinaryQuartic.scaleCoeffs_one]

theorem quarticArchSmallWindowOrbit_iff (r f : QuarticArchSpace K) :
    f∈quarticArchSmallWindowOrbit r ↔
      ∀ v : InfinitePlace K,∃ x : Fin 3→v.Completion,
        (∀ i,‖x i‖≤1/4) ∧ quarticArchWindowEquation (r v) (f v) x := by
  constructor
  · rintro ⟨g,hg,rfl⟩ v
    rw [←quarticArchWindowChart_range] at hg
    obtain ⟨x,rfl⟩ := hg
    exact ⟨(x v).val,(quarticArchWindowBox_iff _).mp (x v).property,
      (quarticArchWindowEquation_iff _ _ (x v)).mpr (quarticArchWindowChart_action x r v)⟩
  · intro h
    choose x hx he using h
    let y : QuarticArchWindowParameters K := fun v=>⟨x v,(quarticArchWindowBox_iff _).mpr (hx v)⟩
    refine ⟨quarticArchWindowChart y,fun v _=>⟨y v,rfl⟩,?_⟩
    funext v
    exact (quarticArchWindowChart_action y r v).trans
      ((quarticArchWindowEquation_iff _ _ (y v)).mp (he v)).symm

end SelmerRank


