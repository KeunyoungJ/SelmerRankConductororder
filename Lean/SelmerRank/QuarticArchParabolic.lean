import SelmerRank.QuarticAdjointIntegralGroup

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Matrix.ProjGenLinGroup MulOpposite NumberField MeasureTheory
open scoped Classical NumberField nonZeroDivisors MatrixGroups Topology ENNReal Pointwise

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def quarticArchReal (v : InfinitePlace K) : ℝ →+* v.Completion :=
  if hv : v.IsReal then (Completion.ringEquivRealOfIsReal hv).symm.toRingHom
  else ((Completion.ringEquivComplexOfIsComplex ((v.isReal_or_isComplex).resolve_left hv)).symm.toRingHom).comp
    Complex.ofRealHom

omit [NumberField K] in
theorem quarticArchReal_isometry (v : InfinitePlace K) : Isometry (quarticArchReal v) := by
  unfold quarticArchReal
  split
  · exact (Completion.isometryEquivRealOfIsReal ‹_›).symm.isometry_toFun
  · rename_i hv
    exact (Completion.isometryEquivComplexOfIsComplex
      ((v.isReal_or_isComplex).resolve_left hv)).symm.isometry_toFun.comp Complex.isometry_ofReal

omit [NumberField K] in
theorem quarticArchReal_norm (v : InfinitePlace K) (t : ℝ) : ‖quarticArchReal v t‖=|t| :=
  (quarticArchReal_isometry v).norm_map_of_map_zero (map_zero _) t

section
variable {F : Type} [NormedField F]

def quarticNonzeroUnit (t : F) : Fˣ := if ht : t ≠ 0 then Units.mk0 t ht else 1

theorem quarticNonzeroUnit_val {t : F} (ht : t ≠ 0) : (quarticNonzeroUnit t : F) = t := by
  simp [quarticNonzeroUnit,ht]

theorem quarticNonzeroUnit_mul {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    quarticNonzeroUnit (s*t) = quarticNonzeroUnit s * quarticNonzeroUnit t := by
  apply Units.ext
  rw [Units.val_mul,quarticNonzeroUnit_val hs,quarticNonzeroUnit_val ht,
    quarticNonzeroUnit_val (mul_ne_zero hs ht)]

theorem quarticUpperPGL_inv (t : Fˣ) (b : F) :
    (quarticUpperPGL t b)⁻¹ = quarticUpperPGL t⁻¹ (-((t⁻¹:Fˣ):F)*b) := by
  rw [quarticUpperPGL,←op_inv,←map_inv,quarticUpperGL_inv,quarticUpperPGL]

theorem quarticUpperPGL_continuous {X : Type} [TopologicalSpace X]
    (t : X → Fˣ) (b : X → F) (ht : Continuous (fun x => (t x : F))) (hb : Continuous b) :
    Continuous (fun x => quarticUpperPGL (t x) (b x)) := by
  have hgl (a : X → Fˣ) (c : X → F) (ha : Continuous (fun x => (a x:F))) (hc : Continuous c) :
      Continuous (fun x => (quarticUpperGL (a x) (c x)).val) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;> simp [quarticUpperGL] <;> first | assumption | exact continuous_const
  have hi : Continuous (fun x => ((t x)⁻¹:Fˣ).val) := by
    simp only [Units.val_inv_eq_inv_val]
    exact ht.inv₀ (fun x => (t x).ne_zero)
  have hm : Continuous (fun x => quarticUpperGL (t x) (b x)) := by
    apply Units.continuous_iff.mpr
    refine ⟨hgl t b ht hb,?_⟩
    simp_rw [quarticUpperGL_inv]
    exact hgl _ _ hi (hi.neg.mul hb)
  exact opHomeomorph.continuous.comp (QuotientGroup.continuous_mk.comp hm)

theorem quarticUpperPGL_continuousOn {X : Type} [TopologicalSpace X] {S : Set X}
    (t : X → Fˣ) (b : X → F) (ht : ContinuousOn (fun x => (t x : F)) S)
    (hb : ContinuousOn b S) :
    ContinuousOn (fun x => quarticUpperPGL (t x) (b x)) S := by
  rw [continuousOn_iff_continuous_domRestrict] at ht hb ⊢
  exact quarticUpperPGL_continuous (fun x : S => t x) (fun x : S => b x) ht hb

end

def quarticArchParabolic (K : Type) [Field K] [NumberField K] : Subgroup (QuarticArchGroup K) where
  carrier := {g | ∀ v, ∃ (t : v.Completionˣ) (b : v.Completion), g v = quarticUpperPGL t b}
  one_mem' := fun _ => ⟨1,0,quarticUpperPGL_one.symm⟩
  mul_mem' := by
    intro g h hg hh v
    obtain ⟨t,b,ht⟩ := hg v
    obtain ⟨s,c,hs⟩ := hh v
    exact ⟨s*t,(s:v.Completion)*b+c,by rw [Pi.mul_apply,ht,hs,quarticUpperPGL_mul]⟩
  inv_mem' := by
    intro g hg v
    obtain ⟨t,b,ht⟩ := hg v
    exact ⟨t⁻¹,-((t⁻¹:v.Completionˣ):v.Completion)*b,
      by rw [Pi.inv_apply,ht]; exact quarticUpperPGL_inv t b⟩

end SelmerRank
end

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def quarticArchSplit (r : ℝ) : QuarticArchGroup K :=
  fun v => quarticUpperPGL (quarticNonzeroUnit (quarticArchReal v r))⁻¹ 0

def quarticArchUnipotent (x : ℝ) : QuarticArchGroup K :=
  fun v => quarticUpperPGL 1 (quarticArchReal v x)

theorem quarticArchSplit_mem (r : ℝ) : quarticArchSplit r ∈ quarticArchParabolic K :=
  fun _ => ⟨_,_,rfl⟩

theorem quarticArchUnipotent_mem (x : ℝ) : quarticArchUnipotent x ∈ quarticArchParabolic K :=
  fun _ => ⟨_,_,rfl⟩

theorem quarticArchSplit_mul (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    quarticArchSplit (K:=K) (s*t) = quarticArchSplit s * quarticArchSplit t := by
  funext v
  rw [Pi.mul_apply,quarticArchSplit,quarticArchSplit,quarticArchSplit,quarticUpperPGL_mul,map_mul,
    quarticNonzeroUnit_mul ((map_ne_zero_iff (quarticArchReal v) (quarticArchReal v).injective).mpr hs.ne')
      ((map_ne_zero_iff (quarticArchReal v) (quarticArchReal v).injective).mpr ht.ne'),
    _root_.mul_inv_rev,mul_zero,zero_add]

theorem quarticArchUnipotent_sub (x y : ℝ) :
    (quarticArchUnipotent (K:=K) x)⁻¹ * quarticArchUnipotent y = quarticArchUnipotent (y-x) := by
  funext v
  simp only [Pi.mul_apply,Pi.inv_apply,quarticArchUnipotent,quarticUpperPGL_inv,quarticUpperPGL_mul]
  simp [sub_eq_add_neg,add_comm]

theorem quarticArchUnipotent_continuous : Continuous (quarticArchUnipotent (K:=K)) := by
  apply continuous_pi
  intro v
  exact quarticUpperPGL_continuous (fun _ : ℝ => (1:v.Completionˣ))
    (quarticArchReal v) continuous_const (quarticArchReal_isometry v).continuous

theorem quarticArchSplit_continuousOn :
    ContinuousOn (quarticArchSplit (K:=K)) (Set.Ioi 0) := by
  apply continuousOn_pi.mpr
  intro v
  have hn (x : ℝ) (hx : x ∈ Set.Ioi (0:ℝ)) : quarticArchReal v x ≠ 0 :=
    (map_ne_zero_iff (quarticArchReal v) (quarticArchReal v).injective).mpr (ne_of_gt hx)
  apply quarticUpperPGL_continuousOn (fun x => (quarticNonzeroUnit (quarticArchReal v x))⁻¹)
    (fun _ => 0) _ continuousOn_const
  apply ((quarticArchReal_isometry v).continuous.continuousOn.inv₀ hn).congr
  intro x hx
  simp only [Pi.inv_apply,Units.val_inv_eq_inv_val,quarticNonzeroUnit_val (hn x hx)]

theorem quarticArchSplit_conj (r : ℝ) (hr : 0 < r)
    (v : InfinitePlace K) (t : v.Completionˣ) (b : v.Completion) :
    (quarticArchSplit r v)⁻¹ * quarticUpperPGL t b * quarticArchSplit r v =
      quarticUpperPGL t (quarticArchReal v r⁻¹*b) := by
  have hn := (map_ne_zero_iff (quarticArchReal v) (quarticArchReal v).injective).mpr hr.ne'
  simp only [quarticArchSplit,quarticUpperPGL_inv,quarticUpperPGL_mul,inv_inv,mul_zero,zero_add,add_zero,
    Units.val_inv_eq_inv_val,quarticNonzeroUnit_val hn,map_inv₀]
  rw [mul_left_comm,inv_mul_cancel,mul_one]

theorem quarticArchUnipotent_contract (r : ℝ) (hr : 1 ≤ r) (x : ℝ) :
    (quarticArchSplit (K:=K) r)⁻¹ * quarticArchUnipotent x * quarticArchSplit r =
      quarticArchUnipotent (x/r) := by
  funext v
  rw [Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,quarticArchUnipotent,quarticArchUnipotent,
    quarticArchSplit_conj r (zero_lt_one.trans_le hr),div_eq_inv_mul,map_mul]

theorem quarticArchUnipotent_size (v : InfinitePlace K) (x : ℝ) :
    |x| ≤ ‖quarticArchAdjointEntry (quarticArchUnipotent x) v 1 1 0 1‖ := by
  unfold quarticArchAdjointEntry quarticArchUnipotent
  rw [(quarticUpper_adjoint_entries 1 (quarticArchReal v x)).2.2,quarticArchReal_norm]

end SelmerRank
end

section
namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def quarticArchParabolicContract (x : QuarticArchGroup K × ℝ) : QuarticArchGroup K :=
  fun v => quarticUpperPGL (quarticNonzeroUnit (quarticArchAdjointEntry x.1 v 0 1 0 1))
    (quarticArchReal v x.2 * quarticArchAdjointEntry x.1 v 1 1 0 1)

theorem quarticArchParabolicContract_continuousOn :
    ContinuousOn (quarticArchParabolicContract (K:=K))
      ((quarticArchParabolic K : Set (QuarticArchGroup K)) ×ˢ Set.Icc 0 1) := by
  apply continuousOn_pi.mpr
  intro v
  let t := fun x : QuarticArchGroup K × ℝ => quarticArchAdjointEntry x.1 v 0 1 0 1
  let b := fun x : QuarticArchGroup K × ℝ => quarticArchReal v x.2 * quarticArchAdjointEntry x.1 v 1 1 0 1
  let S := (quarticArchParabolic K : Set (QuarticArchGroup K)) ×ˢ Set.Icc (0:ℝ) 1
  have ht : Continuous t := (quarticArchAdjointEntry_continuous v 0 1 0 1).comp continuous_fst
  have hb : Continuous b := ((quarticArchReal_isometry v).continuous.comp continuous_snd).mul
    ((quarticArchAdjointEntry_continuous v 1 1 0 1).comp continuous_fst)
  have hu : ContinuousOn (fun x => (quarticNonzeroUnit (t x):v.Completion)) S := by
    refine ht.continuousOn.congr ?_
    intro x hx
    have hp : x.1 ∈ quarticArchParabolic K := hx.1
    obtain ⟨a,c,he⟩ := hp v
    exact quarticNonzeroUnit_val (t:=t x) (by
      unfold t quarticArchAdjointEntry
      rw [he,(quarticUpper_adjoint_entries a c).1]
      exact a.ne_zero)
  exact quarticUpperPGL_continuousOn (S:=S) (fun x => quarticNonzeroUnit (t x)) b hu hb.continuousOn

theorem quarticArchParabolicContract_eq (g : QuarticArchGroup K) (hg : g ∈ quarticArchParabolic K)
    (r : ℝ) (hr : 1 ≤ r) :
    quarticArchParabolicContract (g,r⁻¹) = (quarticArchSplit r)⁻¹ * g * quarticArchSplit r := by
  funext v
  obtain ⟨t,b,he⟩ := hg v
  have hu : quarticNonzeroUnit t.val=t := Units.ext (quarticNonzeroUnit_val t.ne_zero)
  simp only [quarticArchParabolicContract,quarticArchAdjointEntry,Pi.mul_apply,Pi.inv_apply,he,
    (quarticUpper_adjoint_entries t b).1,(quarticUpper_adjoint_entries t b).2.2,hu,
    quarticArchSplit_conj r (zero_lt_one.trans_le hr)]

/-- The two column norm equations for a projective orthogonal or unitary
matrix in the completion. Both are invariant under changing the lift. -/
def QuarticArchCompactColumns (C : Subgroup (QuarticArchGroup K)) : Prop :=
  ∀ k ∈ C, ∀ (v : InfinitePlace K) (G : GL (Fin 2) v.Completion),
    k v = op (ProjGenLinGroup.mk G) → ∀ i : Fin 2,
      ‖G.val 0 i‖^2 + ‖G.val 1 i‖^2 = ‖G.val.det‖

theorem quarticArchSplit_commute (C : Subgroup (QuarticArchGroup K)) (hc : QuarticArchCompactColumns C)
    (r : ℝ) (hr : 0 < r) (g : QuarticArchGroup K) (hg : g ∈ quarticArchParabolic K) (hk : g ∈ C) :
    Commute (quarticArchSplit r) g := by
  change quarticArchSplit r*g=g*quarticArchSplit r
  funext v
  obtain ⟨t,b,he⟩ := hg v
  have heq := hc g hk v (quarticUpperGL t b) he
  have ht : ‖t.val‖^2=‖t.val‖ := by
    simpa [quarticUpperGL,Matrix.det_fin_two_of] using heq 0
  have ht' : ‖t.val‖=1 := by nlinarith [norm_pos_iff.mpr t.ne_zero]
  have hb : ‖b‖^2+1=‖t.val‖ := by
    simpa [quarticUpperGL,Matrix.det_fin_two_of] using heq 1
  have hb' : b=0 := norm_eq_zero.mp (by nlinarith)
  rw [Pi.mul_apply,Pi.mul_apply,he,hb']
  have hconj := quarticArchSplit_conj r hr v t 0
  rw [mul_zero] at hconj
  have h := congrArg (fun x => quarticArchSplit r v*x) hconj
  simpa only [←mul_assoc,mul_inv_cancel,one_mul] using h.symm

end SelmerRank
end
