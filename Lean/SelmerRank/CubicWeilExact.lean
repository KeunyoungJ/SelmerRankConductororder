import SelmerRank.CubicWeilCoordinates

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilFinite SelmerRank.CubicWeilArch SelmerRank.QuarticArchChart
open SelmerRank.QuarticPoint SelmerRank.CubicPoint
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.CubicWeilUnfold

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

private theorem lower_pivot_ae :
    ∀ᵐ G ∂archGauge K 3, ∀ v, lower (decompose G) v 1 1 ≠ 0 := by
  have hm : MeasurableSet {G : Arch 3 K | ∀ v, lower (decompose G) v 1 1 ≠ 0} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro v
    exact ((isOpen_ne_fun (f:=fun B : Arch 2 K => B v 1 1)
      (by fun_prop) continuous_const).measurableSet).preimage (lower_measurable.comp decompose_measurable)
  have hp : MeasurePreserving (assemble (K:=K)) (archSourceMeasure K) (archGauge K 3) := arch_join
  rw [← hp.map_eq,ae_map_iff hp.measurable.aemeasurable hm]
  let μ (v : InfinitePlace K) := (gauge 2 v.mult (mixedPlaceVolume v)).withDensity (residual v.mult)
  let α (v : InfinitePlace K) := (vecMeasure 3 (mixedPlaceVolume v)).prod
    ((vecMeasure 2 (mixedPlaceVolume v)).prod (μ v))
  let (v : InfinitePlace K) : SigmaFinite (gauge 2 v.mult (mixedPlaceVolume v)) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  let (v : InfinitePlace K) : SigmaFinite (μ v) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  let (v : InfinitePlace K) : SigmaFinite (α v) := by unfold α; infer_instance
  have hloc (v : InfinitePlace K) : ∀ᵐ w ∂α v, w.2.2 1 1 ≠ 0 := by
    have h₀ : ∀ᵐ x ∂vecMeasure 2 (mixedPlaceVolume v), x 1 ≠ 0 := Measure.ae_eval_ne _ _ _
    have h₁ : ∀ᵐ G ∂rowsMeasure 2 (mixedPlaceVolume v), G 1 1 ≠ 0 :=
      (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin 2 => vecMeasure 2 (mixedPlaceVolume v))
        (i:=(1:Fin 2))).eventually h₀
    have h₂ : ∀ᵐ B ∂μ v, B 1 1 ≠ 0 :=
      (withDensity_absolutelyContinuous _ _).ae_le ((withDensity_absolutelyContinuous _ _).ae_le h₁)
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae h₂)
  have h : ∀ᵐ w ∂archSourceMeasure K, ∀ v, lower w v 1 1 ≠ 0 :=
    ae_all_iff.mpr fun v => (Measure.tendsto_eval_ae_ae (μ:=α) (i:=v)).eventually (hloc v)
  filter_upwards [first_ae,h] with w hw h'
  rw [decompose_assemble hw]
  exact h'

omit [NumberField K] in
theorem lower_regular {G : Arch 3 K} (hG : Regular G) (hp : PivotOK G) :
    Regular (lower (decompose G)) := by
  intro v
  change (Matrix.of (decompose G v).2.2).det ≠ 0
  have hh := join_det (decompose G v).1 (hp v) (decompose G v).2
  change (Matrix.of (assemble (decompose G) v)).det = _ at hh
  rw [assemble_decompose hp] at hh
  exact hh.symm.trans_ne (hG v)

theorem ready_ae :
    ∀ᵐ G ∂archGauge K 3, PivotOK G ∧ Generic 1 (lower (decompose G)) := by
  let : Countable (GL (Fin 2) K) := countable_GL K 2
  have h : ∀ᵐ G ∂archGauge K 3, ∀ g : GL (Fin 2) K, ∀ v,
      lower (decompose (right (CubicWeilFinite.block 0 g) G)) v 1 1 ≠ 0 :=
    ae_all_iff.mpr fun _ => (right_preserving _).quasiMeasurePreserving.ae lower_pivot_ae
  filter_upwards [h,arch_regular 3 0] with G hg hG
  have hp : PivotOK G := fun v => (hG v).2
  refine ⟨hp,lower_regular (fun v => (hG v).1) hp,fun g v => ?_⟩
  rw [← lower_right_block hp 0]
  exact hg g v

theorem target_admits (b : Dst K) : VecMem (target b) (e₁ K) :=
  (vecMem_e₁ _ _).mpr (one_mem_first _)

theorem Rel.admits {a : Src K} {b : Dst K} {g : GL (Fin 3) K} (h : Rel a b g) :
    VecMem (source a) a.2.val := by
  rw [← h.2]
  exact h.1.1.mulVec (target_admits b)

theorem rel_exists (a : Src K) (ha : VecMem (source a) a.2.val) :
    ∃ (b : Dst K) (g : GL (Fin 3) K), Rel a b g := by
  obtain ⟨J,L,g,hg,he⟩ := marked_reduce (source a) a.2.val a.2.property ha
  obtain ⟨q,c,h,hh⟩ := cover₂ L
  refine ⟨(J,q,c),g*CubicWeilFinite.block 0 h,hg.mul (lower_arrow hh),?_⟩
  rw [Units.val_mul,← Matrix.mulVec_mulVec,block_e₁,he]

theorem e₁_ne_zero (K : Type) [Field K] : e₁ K ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun h 0 : (1:K) = 0)

def exact₂ (H : Family₂ K) :=
  ∀ i x, ∃! t : quarticBetaArchGroup i, t.val * x ∈ H i

def exact₃ (F : Family₃ K) :=
  ∀ q x, ∃! t : cubicBetaArchGroup (cubicAdelicNormalizedBeta q), t.val * x ∈ F q


/-- At a point with regular lower coordinates, first reduce the lower matrix
and then the translated row. The lower reduction fixes the column e₁. -/
theorem dst_cover (H : Family₂ K) (hH : exact₂ H)
    (b : Dst K) {G : Arch 3 K} (hp : PivotOK G) (hG : Generic 1 (lower (decompose G))) :
    ∃ (b' : Dst K) (g : GL (Fin 3) K), Arrow (target b) (target b') g ∧
      g.val *ᵥ e₁ K = e₁ K ∧ right g G ∈ dst H b' := by
  obtain ⟨J,q,c⟩ := b
  obtain ⟨d,h,hh,hB⟩ := D₂_cover H hH q c _ hG
  let g := CubicWeilFinite.block 0 h
  let T := right g G
  have ht : PivotOK T := pivot_right_block hp 0 h
  have hl : lower (decompose T) ∈ D₂ H q := by
    unfold T g
    rw [lower_right_block hp]
    exact hB
  obtain ⟨r,⟨hr,hu⟩,_⟩ :=
    rowDomain_exact (first J) (tuple₂ q d) (mixedRow (decompose T))
  have ha : Arrow (target (J,q,d)) (target (J,q,d)) (CubicWeilFinite.block r 1) :=
    (arrow_block_iff _ _ _ _ _ _).mpr ⟨rfl,hr,Arrow.one _⟩
  refine ⟨(J,q,d),g*CubicWeilFinite.block r 1,(lower_arrow hh).mul ha,?_,?_⟩
  · rw [Units.val_mul,← Matrix.mulVec_mulVec,block_e₁,block_e₁]
  · rw [← right_mul]
    refine ⟨pivot_right_block ht r 1,?_,?_⟩
    · rw [row_right_shear ht]
      exact hu
    · rw [lower_right_block ht,right_one]
      exact hl

theorem dst_unique (H : Family₂ K) (hH : exact₂ H) {b b' : Dst K}
    {G : Arch 3 K} {g : GL (Fin 3) K} (hg : Arrow (target b) (target b') g)
    (he : g.val *ᵥ e₁ K = e₁ K) (hx : G ∈ dst H b) (hy : right g G ∈ dst H b') :
    b = b' ∧ g = 1 := by
  obtain ⟨J,q,c⟩ := b
  obtain ⟨J',q',c'⟩ := b'
  obtain ⟨rfl,r,h,rfl,hr,hh⟩ := (marked_arrow_iff J J' (tuple₂ q c) (tuple₂ q' c') g).mp ⟨hg,he⟩
  have hl : right h (lower (decompose G)) ∈ D₂ H q' := by
    rw [← lower_right_block hx.1 r]
    exact hy.2.2
  obtain ⟨rfl,rfl,rfl⟩ := D₂_unique H hH hh hx.2.2 hl
  have hu := rowDomain_exact (first J) (tuple₂ q c) (mixedRow (decompose G))
  have hv := hy.2.1
  rw [row_right_shear hx.1] at hv
  have hr' : r = 0 := hu.unique ⟨hr,hv⟩ ⟨fun _ => FractionalIdeal.zero_mem _,by
    simpa only [Pi.zero_apply,map_zero,zero_add] using hx.2.1⟩
  rw [hr',CubicWeilFinite.block_one]
  exact ⟨rfl,rfl⟩

theorem src_unique (F : Family₃ K) (hF : exact₃ F) {a a' : Src K}
    {G : Arch 3 K} {g : GL (Fin 3) K} (hg : Arrow (source a) (source a') g)
    (he : g.val *ᵥ a'.2.val = a.2.val) (hx : G ∈ src F a) (hy : right g G ∈ src F a') :
    a = a' ∧ g = 1 := by
  obtain ⟨⟨q,c⟩,x⟩ := a
  obtain ⟨⟨q',d⟩,x'⟩ := a'
  change Arrow (tuple₃ q c) (tuple₃ q' d) g at hg
  obtain ⟨rfl,rfl,rfl⟩ := D₃_unique F hF hg hx.2 hy.2
  change (1 : GL (Fin 3) K).val *ᵥ x'.val = x.val at he
  rw [Units.val_one,Matrix.one_mulVec] at he
  have : x' = x := Subtype.ext he
  exact ⟨by rw [this],rfl⟩

theorem forward_exact (H : Family₂ K) (hH : exact₂ H) (a : Src K)
    (ha : VecMem (source a) a.2.val) :
    ∀ᵐ G ∂archGauge K 3, ∃! p : Dst K × GL (Fin 3) K,
      Rel a p.1 p.2 ∧ right p.2 G ∈ dst H p.1 := by
  obtain ⟨b,g,hg⟩ := rel_exists a ha
  filter_upwards [(right_preserving g).quasiMeasurePreserving.ae ready_ae] with G hG
  obtain ⟨b',h,hh,he,hd⟩ := dst_cover H hH b hG.1 hG.2
  rw [right_mul] at hd
  have hr : Rel a b' (g*h) := ⟨hg.1.mul hh,by
    rw [Units.val_mul,← Matrix.mulVec_mulVec,he,hg.2]⟩
  refine ⟨(b',g*h),⟨hr,hd⟩,?_⟩
  rintro ⟨b'',k⟩ ⟨hk,hd'⟩
  have hu : (k⁻¹ * (g*h)).val *ᵥ e₁ K = e₁ K := by
    rw [Units.val_mul,← Matrix.mulVec_mulVec,hr.2,← hk.2,Matrix.mulVec_mulVec,
      ← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mulVec]
  have hv : right (k⁻¹ * (g*h)) (right k G) ∈ dst H b' := by
    rw [right_mul,mul_inv_cancel_left]
    exact hd
  obtain ⟨hb,hk'⟩ := dst_unique H hH (hk.1.inv.mul hr.1) hu hd' hv
  exact Prod.ext hb (inv_mul_eq_one.mp hk')

theorem backward_exact (F : Family₃ K) (hF : exact₃ F) (b : Dst K) :
    ∀ᵐ G ∂archGauge K 3, ∃! p : Src K × GL (Fin 3) K,
      Rel p.1 b p.2 ∧ right p.2⁻¹ G ∈ src F p.1 := by
  obtain ⟨q,c,g,hg⟩ := cover₃ (target b)
  filter_upwards [(right_preserving g).quasiMeasurePreserving.ae (generic_ae 2)] with G hG
  obtain ⟨d,h,hh,hd⟩ := D₃_cover F hF q c _ hG
  rw [right_mul] at hd
  let u := (g*h)⁻¹
  let z := u.val *ᵥ e₁ K
  have hz : z ≠ 0 := by
    intro hz
    have he := congrArg (fun y => (u⁻¹).val *ᵥ y) hz
    change (u⁻¹).val *ᵥ (u.val *ᵥ e₁ K) = (u⁻¹).val *ᵥ 0 at he
    rw [Matrix.mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mulVec,
      Matrix.mulVec_zero] at he
    exact e₁_ne_zero K he
  let a : Src K := ((q,d),⟨z,hz⟩)
  have hr : Rel a b u := ⟨(hg.mul hh).inv,rfl⟩
  have hs : right u⁻¹ G ∈ src F a := ⟨hr.admits,by unfold u; rw [inv_inv]; exact hd⟩
  refine ⟨(a,u),⟨hr,hs⟩,?_⟩
  rintro ⟨a',k⟩ ⟨hk,hd'⟩
  have hu : (k*u⁻¹).val *ᵥ a.2.val = a'.2.val := by
    rw [← hr.2,Matrix.mulVec_mulVec,← Units.val_mul,inv_mul_cancel_right,hk.2]
  have hv : right (k*u⁻¹) (right k⁻¹ G) ∈ src F a := by
    rw [right_mul,inv_mul_cancel_left]
    exact hs
  obtain ⟨ha,hk'⟩ := src_unique F hF (hk.1.mul hr.1.inv) hu hd' hv
  exact Prod.ext ha (mul_inv_eq_one.mp hk')

end SelmerRank.CubicWeilUnfold
